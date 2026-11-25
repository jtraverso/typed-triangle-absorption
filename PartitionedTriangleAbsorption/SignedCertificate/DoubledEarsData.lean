/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sym

@[expose] public section

namespace PartitionedTriangleAbsorption.SignedCertificate.TriangleFreeCore

open Finset

def part : Fin 13 → Fin 2 := ![1,0,0,1,0,1,0,0,1,0,0,1,0]

def role (v : Fin 13) : Fin 3 := if v.val < 4 then 0 else if v.val < 7 then 2 else 1

def core : Finset (Sym2 (Fin 13)) := {s(0,1), s(1,2), s(2,3)}

def source : Finset (Sym2 (Fin 13)) :=
  {s(0,10), s(1,10), s(1,11), s(2,11), s(2,12), s(3,12),
   s(0,7), s(1,7), s(1,8), s(2,8), s(2,9), s(3,9)}

def allowed : Finset (Sym2 (Fin 13)) :=
  core ∪ source ∪ univ.filter (fun e => ¬ e.IsDiag ∧ ∃ v : Fin 13, role v = 2 ∧ v ∈ e)

end PartitionedTriangleAbsorption.SignedCertificate.TriangleFreeCore

namespace PartitionedTriangleAbsorption.SignedCertificate.LabelledPathMinimum

open Finset

def part : Fin 14 → Fin 2 := ![0,0,1,0,1,1,1,1,0,0,0,0,1,1]

def role (v : Fin 14) : Fin 3 := if v.val < 4 then 0 else if v.val < 10 then 1 else 2

def core : Finset (Sym2 (Fin 14)) := {s(0,1), s(1,2), s(2,3)}

def source : Finset (Sym2 (Fin 14)) :=
  {s(0,4), s(1,4), s(0,5), s(1,5), s(1,6), s(2,6),
    s(1,7), s(2,7), s(2,8), s(3,8), s(2,9), s(3,9)}

def allowed : Finset (Sym2 (Fin 14)) :=
  core ∪ source ∪ univ.filter (fun e => ¬ e.IsDiag ∧ ∃ v : Fin 14, role v = 2 ∧ v ∈ e)

end PartitionedTriangleAbsorption.SignedCertificate.LabelledPathMinimum

namespace PartitionedTriangleAbsorption.SignedCertificate.SubdividedClawMinimum

open Finset

def part : Fin 24 → Fin 2 := ![0,0,0,1,1,1,0,1,1,0,0,0,1,0,1,0,0,1,1,1,1,1,1,0]

def role (v : Fin 24) : Fin 3 := if v.val < 7 then 0 else if v.val < 12 then 2 else 1

def core : Finset (Sym2 (Fin 24)) := {s(0,1), s(1,4), s(0,2), s(2,5), s(0,3), s(3,6)}

def source : Finset (Sym2 (Fin 24)) :=
  {s(0,18), s(1,18), s(0,12), s(1,12), s(1,19), s(4,19),
    s(1,13), s(4,13), s(0,20), s(2,20), s(0,14), s(2,14),
    s(2,21), s(5,21), s(2,15), s(5,15), s(0,22), s(3,22),
    s(0,16), s(3,16), s(3,23), s(6,23), s(3,17), s(6,17)}

def allowed : Finset (Sym2 (Fin 24)) :=
  core ∪ source ∪ univ.filter (fun e => ¬ e.IsDiag ∧ ∃ v : Fin 24, role v = 2 ∧ v ∈ e)

def touch (i j : Fin 6) : Prop :=
  i.val / 2 = j.val / 2 ∨ (i.val % 2 = 0 ∧ j.val % 2 = 0)

def noIsolated (S : Finset (Fin 6)) : Prop :=
  ∀ i : S, ∃ j : S, i.val ≠ j.val ∧ touch i.val j.val

end PartitionedTriangleAbsorption.SignedCertificate.SubdividedClawMinimum

namespace PartitionedTriangleAbsorption.SignedCertificate.DoubledEarEquality

variable {V : Type*} [DecidableEq V]

def centre (r : V → Fin 3) (e : Sym2 V) : Prop := e.map r = s(0,0)

def rim (r : V → Fin 3) (e : Sym2 V) : Prop := e.map r = s(0,1)

instance (r : V → Fin 3) : DecidablePred (centre r) := fun _ =>
  inferInstanceAs (Decidable (_ = _))

instance (r : V → Fin 3) : DecidablePred (rim r) := fun _ =>
  inferInstanceAs (Decidable (_ = _))

def shape (r : V → Fin 3) (t : Finset V) : Multiset (Fin 3) := t.val.map r

def Positive (r : V → Fin 3) (t : Finset V) : Prop :=
  shape r t = {0,0,1} ∨ shape r t = {0,1,2} ∨ shape r t = {2,2,2}

def Negative (r : V → Fin 3) (t : Finset V) : Prop :=
  shape r t = {0,0,2} ∨ shape r t = {1,2,2}

end PartitionedTriangleAbsorption.SignedCertificate.DoubledEarEquality
