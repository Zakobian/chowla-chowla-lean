import ChowlaChowlaUnconditional

/-!
# Axiom Verification Driver — Chowla–Chowla Conjecture (Unconditional)

Run `lake env lean CheckAxioms.lean` after `lake build`.
Every theorem below must depend strictly on a subset of Lean's three standard
foundational axioms: `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms ChowlaChowla.chowla_chowla_joint_algebraicIndependent_ratFunc
#print axioms ChowlaChowla.chowla_chowla_joint_poly_ne_zero
#print axioms ChowlaChowla.chowla_chowla_single_degree_algebraicIndependent_ratFunc
#print axioms ChowlaChowla.chowla_chowla_single_degree_poly_ne_zero
#print axioms ChowlaChowla.chowla_chowla_cubic
#print axioms ChowlaChowla.chowla_chowla_quartic
