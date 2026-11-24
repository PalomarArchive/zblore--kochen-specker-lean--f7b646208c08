/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Kochen–Specker theorem

Kochen and Specker (*The Problem of Hidden Variables in Quantum Mechanics*, J. Math. Mech. 17
(1967), 59–87): in a Hilbert space of dimension `d ≥ 3` there is no way to assign `true` or
`false` to every vector so that each orthonormal basis has exactly one `true` vector.

`𝕜` is `ℝ` or `ℂ` (any `RCLike` field) and the space is `𝕜ᵈ`, `EuclideanSpace 𝕜 (Fin d)`. The map
`v` is defined on all vectors; nothing is assumed about its values off unit vectors or under
phases. For `d = 2` such a map exists, so the hypothesis `3 ≤ d` is needed. The theorem ends in
`sorry`.
-/

@[expose] public section

namespace KochenSpecker

/-- **The Kochen–Specker theorem.** For `d ≥ 3`, no map from `𝕜ᵈ` to `Bool` is `true` on exactly
one vector of every orthonormal basis. -/
theorem kochen_specker {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ v : EuclideanSpace 𝕜 (Fin d) → Bool,
      ∀ b : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)), ∃! i, v (b i) = true := by
  sorry

end KochenSpecker
