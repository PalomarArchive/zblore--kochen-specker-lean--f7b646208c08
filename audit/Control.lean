/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import KochenSpecker

/-!
# Controls

* The positive controls below are named theorems, and each one's axioms are checked with
  `#guard_msgs`, so none of them can come to rest on `sorry` (or on the canary at the end of this
  file) without failing.
* The hypothesis `3 ≤ d` is needed: in `ℝ²` there is a valuation (`two_dim_valuation`). It is
  `true` on `x` when the angle of `x` modulo `π` lies in `[0, π/2)`, that is when `x₀ x₁ > 0`, or
  `x₁ = 0` and `x₀ ≠ 0`; a unit vector and its orthogonal partner differ by `π/2`, so exactly one
  of them qualifies.
* The theorem applies over both fields: `real_three` and `complex_three`.
* The checker does not accept a refutation for free: a bare `leaf` is rejected for Peres's
  system (`leaf_rejected`), so `check_ok` rests on the case split.
* The axiom audit would catch a `sorry`: `#print axioms` reports `sorryAx` for an unproved
  statement. This canary comes last, so that no control above can use it.
-/

open KochenSpecker

namespace KochenSpecker.Control

/-- One of two orthonormal vectors of `ℝ²` has angle in `[0, π/2)` modulo `π`; not both. -/
public theorem quarter_iff {a b c d : ℝ} (h1 : a * a + b * b = 1) (h2 : c * c + d * d = 1)
    (h3 : a * c + b * d = 0) :
    (0 < a * b ∨ (b = 0 ∧ a ≠ 0)) ↔ ¬ (0 < c * d ∨ (d = 0 ∧ c ≠ 0)) := by
  have key : (a * b) * (c * d) = -(b * d) ^ 2 := by
    calc (a * b) * (c * d) = (a * c) * (b * d) := by ring
      _ = -(b * d) ^ 2 := by rw [show a * c = -(b * d) by linarith]; ring
  by_cases ha : a = 0
  · subst ha
    have hb : b * b = 1 := by linarith
    have hd : d = 0 := by
      have : b * d = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · rw [h] at hb; norm_num at hb
      · exact h
    subst hd
    have hc : c ≠ 0 := by rintro rfl; norm_num at h2
    simp [hc]
  by_cases hb : b = 0
  · subst hb
    have hc : c = 0 := by
      have : a * c = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left ha
    subst hc
    have hd : d ≠ 0 := by rintro rfl; norm_num at h2
    simp [ha, hd]
  have hc : c ≠ 0 := by
    rintro rfl
    have hd : d = 0 := (mul_eq_zero.1 (by linarith : b * d = 0)).resolve_left hb
    rw [hd] at h2
    norm_num at h2
  have hd : d ≠ 0 := by
    rintro rfl
    have : a * c = 0 := by linarith
    exact (mul_ne_zero ha hc) this
  have hbd : 0 < (b * d) ^ 2 := by positivity
  simp only [hb, hd, false_and, or_false]
  constructor
  · intro hab hcd
    nlinarith [mul_pos hab hcd]
  · intro hcd
    by_contra hab
    push Not at hab hcd
    have hab' : a * b < 0 := lt_of_le_of_ne hab (mul_ne_zero ha hb)
    have hcd' : c * d < 0 := lt_of_le_of_ne hcd (mul_ne_zero hc hd)
    nlinarith [mul_pos_of_neg_of_neg hab' hcd']

/-- **The hypothesis `3 ≤ d` is needed:** `ℝ²` has a Kochen–Specker valuation. -/
public theorem two_dim_valuation :
    ∃ v : EuclideanSpace ℝ (Fin 2) → Bool,
      ∀ b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), ∃! i, v (b i) = true := by
  refine ⟨fun x => decide (0 < x 0 * x 1 ∨ (x 1 = 0 ∧ x 0 ≠ 0)), fun b => ?_⟩
  have hon := orthonormal_iff_ite.1 b.orthonormal
  have ip : ∀ i j, inner ℝ (b i) (b j) = b i 0 * b j 0 + b i 1 * b j 1 := fun i j => by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h1 : b 0 0 * b 0 0 + b 0 1 * b 0 1 = 1 := by
    rw [← ip, hon 0 0, ite_eq_left rfl]
  have h2 : b 1 0 * b 1 0 + b 1 1 * b 1 1 = 1 := by
    rw [← ip, hon 1 1, ite_eq_left rfl]
  have h3 : b 0 0 * b 1 0 + b 0 1 * b 1 1 = 0 := by
    rw [← ip, hon 0 1, ite_eq_right (by decide)]
  have key := quarter_iff h1 h2 h3
  by_cases hx : 0 < b 0 0 * b 0 1 ∨ (b 0 1 = 0 ∧ b 0 0 ≠ 0)
  · refine ⟨0, by simpa using hx, fun j hj => ?_⟩
    fin_cases j
    · rfl
    · exact absurd (by simpa using hj) (key.1 hx)
  · refine ⟨1, by simpa using not_not.1 (mt key.2 hx), fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by simpa using hj) hx
    · rfl

/-- The theorem in `ℝ³`. -/
public theorem real_three :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 3) → Bool,
      ∀ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ∃! i, v (b i) = true :=
  kochen_specker le_rfl

/-- The theorem in `ℂ³`. -/
public theorem complex_three :
    ¬ ∃ v : EuclideanSpace ℂ (Fin 3) → Bool,
      ∀ b : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)), ∃! i, v (b i) = true :=
  kochen_specker le_rfl

/-- The checker rejects an empty case split for Peres's system. -/
public theorem leaf_rejected : refutes Peres.sys [] .close = false := by decide

/-! ### No positive control rests on `sorry` -/

/--
info: 'KochenSpecker.Control.two_dim_valuation' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_dim_valuation

/--
info: 'KochenSpecker.Control.real_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms real_three

/--
info: 'KochenSpecker.Control.complex_three' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complex_three

/-- info: 'KochenSpecker.Control.leaf_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_rejected

/-! ### The canary, last -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
public theorem unproved : ∀ n : ℕ, Nonempty (Fin n) := by
  sorry

/-- info: 'KochenSpecker.Control.unproved' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms unproved

end KochenSpecker.Control
