/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import KochenSpecker

/-!
# Axioms of the main results

Fails if the theorem, its general form, either base case, or the second route for `d ≥ 4` comes to
depend on anything beyond Lean's three standard axioms. In particular no `native_decide`
(`Lean.ofReduceBool`): the certificate is checked by `decide`, in the kernel.
-/

/--
info: 'KochenSpecker.kochen_specker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KochenSpecker.kochen_specker

/--
info: 'KochenSpecker.not_isValuation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KochenSpecker.not_isValuation

/--
info: 'KochenSpecker.Peres.not_isValuation_three' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KochenSpecker.Peres.not_isValuation_three

/--
info: 'KochenSpecker.kochen_specker_of_four_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KochenSpecker.kochen_specker_of_four_le

/--
info: 'KochenSpecker.Cabello.not_isValuation_four' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KochenSpecker.Cabello.not_isValuation_four
