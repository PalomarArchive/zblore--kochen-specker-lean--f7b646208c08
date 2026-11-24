/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Data.List.Basic

/-!
# A checked case-split refutation of Kochen–Specker colourings

A *system* is a list of pairs and a list of triads of natural-number labels. A *colouring* of a
system gives each label a truth value so that no pair has both labels `true` and every triad has
exactly one label `true`.

A certificate is a binary tree of case splits. `check S ρ c` evaluates it under a partial
assignment `ρ`: a `leaf` closes a branch when `ρ` already violates a constraint (two `true`s on a
pair or a triad, or three `false`s on a triad), and `split v t f` checks `t` with `v` set `true`
and `f` with `v` set `false`. `uncolourable_of_check` shows that a certificate accepted from the
empty assignment rules out every colouring. Certificates are generated outside Lean
(`scripts/peres33.py`) and checked here by the kernel; nothing computed outside Lean is trusted.
-/

@[expose] public section

namespace KochenSpecker

/-- A partial assignment of truth values to labels; the first entry for a label wins. -/
abbrev Asg := List (ℕ × Bool)

/-- The value a partial assignment gives a label, if any. -/
def look : Asg → ℕ → Option Bool
  | [], _ => none
  | (w, b) :: ρ, v => if w = v then some b else look ρ v

/-- Pairs and triads of labels. -/
structure Sys where
  pairs : List (ℕ × ℕ)
  triads : List (ℕ × ℕ × ℕ)

/-- `c` colours `S`: no pair is all `true`, and each triad has exactly one `true`. -/
def Colours (S : Sys) (c : ℕ → Bool) : Prop :=
  (∀ p ∈ S.pairs, ¬ (c p.1 = true ∧ c p.2 = true)) ∧
  (∀ t ∈ S.triads, (c t.1 && !c t.2.1 && !c t.2.2) || (!c t.1 && c t.2.1 && !c t.2.2) ||
      (!c t.1 && !c t.2.1 && c t.2.2) = true)

/-- `c` extends the partial assignment `ρ`. -/
def Agrees (c : ℕ → Bool) (ρ : Asg) : Prop := ∀ v b, look ρ v = some b → c v = b

/-- The number of labels among three that `ρ` sets to `b`. -/
def countIs (ρ : Asg) (b : Bool) (t : ℕ × ℕ × ℕ) : ℕ :=
  (if look ρ t.1 = some b then 1 else 0) + (if look ρ t.2.1 = some b then 1 else 0) +
    (if look ρ t.2.2 = some b then 1 else 0)

/-- `ρ` already violates a constraint of `S`. -/
def conflict (S : Sys) (ρ : Asg) : Bool :=
  S.pairs.any (fun p => look ρ p.1 = some true ∧ look ρ p.2 = some true) ||
    S.triads.any (fun t => 2 ≤ countIs ρ true t ∨ countIs ρ false t = 3)

/-- A case-split certificate. -/
inductive Cert where
  | leaf
  | split (v : ℕ) (t f : Cert)

/-- Evaluate a certificate under a partial assignment. -/
def check (S : Sys) : Asg → Cert → Bool
  | ρ, .leaf => conflict S ρ
  | ρ, .split v t f => check S ((v, true) :: ρ) t && check S ((v, false) :: ρ) f

theorem agrees_cons {c : ℕ → Bool} {ρ : Asg} {v : ℕ} {b : Bool} (h : Agrees c ρ)
    (hv : c v = b) : Agrees c ((v, b) :: ρ) := by
  intro w b' hw
  simp only [look] at hw
  split_ifs at hw with hvw
  · cases hw
    exact hvw ▸ hv
  · exact h w b' hw

/-- What `ρ` says about a label agrees with the colouring. -/
theorem look_eq {c : ℕ → Bool} {ρ : Asg} (h : Agrees c ρ) (v : ℕ) :
    look ρ v = none ∨ look ρ v = some (c v) := by
  rcases hl : look ρ v with _ | b
  · exact Or.inl rfl
  · exact Or.inr (by rw [h v b hl])

/-- A colouring that extends `ρ` meets no conflict in `ρ`. -/
theorem conflict_eq_false {S : Sys} {c : ℕ → Bool} {ρ : Asg} (hc : Colours S c)
    (h : Agrees c ρ) : conflict S ρ = false := by
  simp only [conflict, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq]
  refine ⟨fun p hp ⟨h1, h2⟩ => hc.1 p hp ⟨h p.1 true h1, h p.2 true h2⟩, fun t ht => ?_⟩
  have h3 := hc.2 t ht
  rcases look_eq h t.1 with e1 | e1 <;> rcases look_eq h t.2.1 with e2 | e2 <;>
    rcases look_eq h t.2.2 with e3 | e3 <;>
    · simp only [countIs, e1, e2, e3]
      cases hx : c t.1 <;> cases hy : c t.2.1 <;> cases hz : c t.2.2 <;> simp_all

/-- An accepted certificate leaves no colouring that extends `ρ`. -/
theorem not_agrees_of_check (S : Sys) {c : ℕ → Bool} (hc : Colours S c) :
    ∀ (cert : Cert) (ρ : Asg), check S ρ cert = true → ¬ Agrees c ρ
  | .leaf, ρ, hchk, h => by
    simp only [check] at hchk
    rw [conflict_eq_false hc h] at hchk
    exact Bool.false_ne_true hchk
  | .split v t f, ρ, hchk, h => by
    simp only [check, Bool.and_eq_true] at hchk
    cases hv : c v
    · exact not_agrees_of_check S hc f _ hchk.2 (agrees_cons h hv)
    · exact not_agrees_of_check S hc t _ hchk.1 (agrees_cons h hv)

/-- A certificate accepted from the empty assignment rules out every colouring. -/
theorem uncolourable_of_check (S : Sys) (cert : Cert) (h : check S [] cert = true) :
    ¬ ∃ c, Colours S c := by
  rintro ⟨c, hc⟩
  exact not_agrees_of_check S hc cert [] h (fun _ _ hv => by simp [look] at hv)

end KochenSpecker
