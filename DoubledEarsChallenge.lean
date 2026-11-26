/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.Bounds.Defs

/-!
# Sharp bounds for typed triangle absorbers of doubled ears

Each core edge supports two ears. Their four incident edges belong to the source.
A reserve absorbs the source when both the reserve alone and its union with the
source admit edge decompositions into triangles meeting both vertex classes.
The first four theorems give a counting bound, its protected-centre consequence,
an equality criterion and a transfer with a disjoint return set. The last four
give two path minima and the optimum and triple obstruction for a subdivided claw.
The finite graphs below specify the host edges and vertex labels in those examples.
-/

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

namespace PartitionedTriangleAbsorption

open Finset

variable {V : Type*} [DecidableEq V] {t : ℕ}

def triEdges (s : Finset V) : Finset (Sym2 V) := s.sym2.filter (fun e => ¬ e.IsDiag)

def IsTypedTri (p : V → Fin t) (F : Finset (Multiset (Fin t))) (s : Finset V) : Prop :=
  s.card = 3 ∧ s.val.map p ∈ F

def IsDecomp (p : V → Fin t) (F : Finset (Multiset (Fin t))) (E : Finset (Sym2 V))
    (D : Finset (Finset V)) : Prop :=
  (∀ s ∈ D, IsTypedTri p F s) ∧ (D : Set (Finset V)).PairwiseDisjoint triEdges ∧
    D.biUnion triEdges = E

def HasDecomp (p : V → Fin t) (F : Finset (Multiset (Fin t))) (E : Finset (Sym2 V)) : Prop :=
  ∃ D, IsDecomp p F E D

end PartitionedTriangleAbsorption

namespace PartitionedTriangleAbsorption.TypedApplicationLinks

open Finset

-- Fix the instance for the two labels used in the original type dictionary.
@[local instance 2000] theorem F0._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (1 + 1) := @Nat.instNeZeroSucc 1

def F0 : Finset (Multiset (Fin 2)) := {{0, 0, 1}, {0, 1, 1}}

end PartitionedTriangleAbsorption.TypedApplicationLinks

namespace PartitionedTriangleAbsorption.SignedCertificate

open Finset TypedApplicationLinks

variable {V : Type*} [DecidableEq V]

def IsAbsorber (p : V → Fin 2) (P A : Finset (Sym2 V)) : Prop :=
  Disjoint A P ∧ HasDecomp p F0 A ∧ HasDecomp p F0 (A ∪ P)

def IsTwoMode (p : V → Fin 2) (P A Q : Finset (Sym2 V)) : Prop :=
  Disjoint P A ∧ Disjoint P Q ∧ Disjoint A Q ∧ HasDecomp p F0 Q ∧
    HasDecomp p F0 (A ∪ P) ∧ HasDecomp p F0 (A ∪ Q)

end PartitionedTriangleAbsorption.SignedCertificate

namespace PartitionedTriangleAbsorption.SignedCertificate.DoubledEarEquality

open Finset TypedApplicationLinks

variable {V : Type*} [DecidableEq V]

def unionEdges (D : Finset (Finset V)) : Finset (Sym2 V) := D.biUnion triEdges

/-- The incidence form of the routing data. The negative packing assigns
auxiliaries to core edges and closes split ears. In the positive packing,
the shared non-source inventory permutes the spokes and decomposes the
auxiliary graph. -/
def HasRoutingModes (p : V → Fin 2) (r : V → Fin 3)
    (H C P : Finset (Sym2 V)) : Prop :=
  ∃ D N : Finset (Finset V),
    IsDecomp p F0 (unionEdges D) D ∧ IsDecomp p F0 (unionEdges N) N ∧
    unionEdges D ⊆ H ∧
    (∀ t ∈ D, Positive r t) ∧ (∀ t ∈ N, Negative r t) ∧
    (unionEdges N).filter (centre r) = C ∧
    (unionEdges D).filter (rim r) = P ∧
    (unionEdges D).filter (fun e => ¬ rim r e) = unionEdges N

theorem core_sensitive_bound (p : V → Fin 2) (r : V → Fin 3)
    (A P : Finset (Sym2 V)) (habs : IsAbsorber p P A)
    (hP : ∀ e ∈ P, rim r e)
    (hA : ∀ e ∈ A, ¬ rim r e ∧ e.map r ≠ s(1,1))
    (m : ℕ) (hsize : P.card = 4 * m) :
    12 * m ≤ A.card + 6 * (A.filter (centre r)).card := by
  sorry

theorem protected_centres_bound (p : V → Fin 2) (r : V → Fin 3)
    (A P : Finset (Sym2 V)) (habs : IsAbsorber p P A)
    (hP : ∀ e ∈ P, rim r e)
    (hA : ∀ e ∈ A, ¬ rim r e ∧ e.map r ≠ s(1,1))
    (Z : Set V) (hZ : ∀ x, r x = 0 → x ∈ Z)
    (hProtect : ∀ x y, s(x,y) ∈ A → ¬ (x ∈ Z ∧ y ∈ Z))
    (m : ℕ) (hsize : P.card = 4 * m) : 12 * m ≤ A.card := by
  sorry

theorem optimum_iff_routing_modes (p : V → Fin 2) (r : V → Fin 3)
    (H C P : Finset (Sym2 V))
    (hP : ∀ e ∈ P, rim r e) (hPH : P ⊆ H)
    (hH : ∀ e ∈ H, e.map r ≠ s(1,1) ∧
      (rim r e → e ∈ P) ∧ (centre r e → e ∈ C))
    (hsize : P.card = 4 * C.card) :
    (∃ A, A ⊆ H ∧ IsAbsorber p P A ∧ A.card = 6 * C.card) ↔ HasRoutingModes p r H C P := by
  sorry

theorem twoMode_of_routing_modes (p : V → Fin 2) (r : V → Fin 3)
    (H C P Q : Finset (Sym2 V)) (hP : ∀ e ∈ P, rim r e) (hPH : P ⊆ H)
    (hH : ∀ e ∈ H, e.map r ≠ s(1,1) ∧
      (rim r e → e ∈ P) ∧ (centre r e → e ∈ C))
    (hsize : P.card = 4 * C.card) (hr : HasRoutingModes p r H C P)
    (hQ : HasDecomp p F0 Q) (hQH : Disjoint Q H) :
    ∃ A, A ⊆ H ∧ IsTwoMode p P A Q ∧ A.card = 6 * C.card := by
  sorry

end PartitionedTriangleAbsorption.SignedCertificate.DoubledEarEquality

namespace PartitionedTriangleAbsorption.SignedCertificate.TriangleFreeCore

open Finset TypedApplicationLinks

theorem minimum_path_absorber :
    IsLeast {n : ℕ | ∃ A : Finset (Sym2 (Fin 13)), A ⊆ allowed ∧
      IsAbsorber part source A ∧ A.card = n} (6 * core.card) := by
  sorry

end PartitionedTriangleAbsorption.SignedCertificate.TriangleFreeCore

namespace PartitionedTriangleAbsorption.SignedCertificate.LabelledPathMinimum

open Finset TypedApplicationLinks

theorem minimum_labelled_path_absorber :
    IsLeast {n : ℕ | ∃ A : Finset (Sym2 (Fin 14)), A ⊆ allowed ∧
      IsAbsorber part source A ∧ A.card = n} 21 := by
  sorry

end PartitionedTriangleAbsorption.SignedCertificate.LabelledPathMinimum

namespace PartitionedTriangleAbsorption.SignedCertificate.SubdividedClawMinimum

open Finset TypedApplicationLinks

theorem minimum_subdivided_claw_absorber :
    IsLeast {n : ℕ | ∃ A : Finset (Sym2 (Fin 24)), A ⊆ allowed ∧
      IsAbsorber part source A ∧ A.card = n} 36 := by
  sorry

theorem no_connected_triple_partition :
    ¬ ∃ S T : Finset (Fin 6), S.card = 3 ∧ T.card = 3 ∧
      S ∪ T = univ ∧ noIsolated S ∧ noIsolated T := by
  sorry

end PartitionedTriangleAbsorption.SignedCertificate.SubdividedClawMinimum
