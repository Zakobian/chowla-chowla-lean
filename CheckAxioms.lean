import ChowlaChowlaUnconditional
import ChowlaChowlaClassicalForm

/-!
# Axiom Verification Driver — Chowla–Chowla Conjecture (Unconditional)

Run `lake env lean CheckAxioms.lean` after `lake build`.
Every theorem below must depend on no axioms outside Lean's three standard
foundational axioms: `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms ChowlaChowla.chowla_chowla_joint_algebraicIndependent_ratFunc
#print axioms ChowlaChowla.chowla_chowla_joint_poly_ne_zero
#print axioms ChowlaChowla.chowla_chowla_single_degree_algebraicIndependent_ratFunc
#print axioms ChowlaChowla.chowla_chowla_single_degree_poly_ne_zero
#print axioms ChowlaChowla.chowla_chowla_cubic
#print axioms ChowlaChowla.chowla_chowla_quartic

-- Classical form (ordinary derivatives d/dq, holomorphic on the unit disk): `ChowlaChowlaClassicalForm.lean`
#print axioms ChowlaChowla.chowla_chowla_joint_algebraicIndependent_deriv
#print axioms ChowlaChowla.chowla_chowla_joint_no_algebraic_ODE
#print axioms ChowlaChowla.chowla_chowla_no_algebraic_ODE
#print axioms ChowlaChowla.chowla_chowla_no_algebraic_ODE_on_disk
#print axioms ChowlaChowla.chowla_chowla_cubic_classical
