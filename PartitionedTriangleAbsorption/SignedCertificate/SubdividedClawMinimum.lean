/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PartitionedTriangleAbsorption.SignedCertificate.TriangleFreeCore

@[expose] public section

namespace PartitionedTriangleAbsorption.SignedCertificate.SubdividedClawMinimum

open Finset TypedApplicationLinks DoubleHexagon

/-! The core has centre 0, intermediate vertices 1–3, and leaves 4–6.
Its auxiliary vertices are 7–11 and its ears are 12–23. -/

def absorber : Finset (Sym2 (Fin 24)) :=
  {s(0,1), s(0,7), s(1,7), s(8,9), s(8,12), s(9,12),
    s(1,4), s(1,9), s(4,9), s(7,9), s(7,13), s(9,13),
    s(0,2), s(0,8), s(2,8), s(9,10), s(9,14), s(10,14),
    s(2,5), s(2,10), s(5,10), s(8,10), s(8,15), s(10,15),
    s(0,3), s(0,9), s(3,9), s(7,11), s(7,16), s(11,16),
    s(3,6), s(3,11), s(6,11), s(9,11), s(9,17), s(11,17)}

def lowerMode : Finset (Finset (Fin 24)) :=
  {{0,1,7}, {8,9,12}, {1,4,9}, {7,9,13}, {0,2,8}, {9,10,14},
    {2,5,10}, {8,10,15}, {0,3,9}, {7,11,16}, {3,6,11}, {9,11,17}}

def upperMode : Finset (Finset (Fin 24)) :=
  {{0,1,18}, {0,8,12}, {1,9,12}, {1,4,19}, {1,7,13}, {4,9,13},
    {0,2,20}, {0,9,14}, {2,10,14}, {2,5,21}, {2,8,15}, {5,10,15},
    {0,3,22}, {0,7,16}, {3,11,16}, {3,6,23}, {3,9,17}, {6,11,17},
    {7,9,11}, {8,9,10}}

private theorem lowerMode_ok : IsDecomp part F0 absorber lowerMode := by
  refine ⟨?_, pairwiseDisjoint_of_forall ?_, ?_⟩
  · have h : ∀ t : lowerMode, t.val.card = 3 ∧ t.val.val.map part ∈ F0 := by decide +kernel
    exact fun t ht => h ⟨t, ht⟩
  · have h : ∀ x y : lowerMode, x.val ≠ y.val → Disjoint (triEdges x.val) (triEdges y.val) := by
      decide +kernel
    exact fun x hx y hy => h ⟨x, hx⟩ ⟨y, hy⟩
  · decide +kernel

private theorem upperMode_ok : IsDecomp part F0 (absorber ∪ source) upperMode := by
  refine ⟨?_, pairwiseDisjoint_of_forall ?_, ?_⟩
  · have h : ∀ t : upperMode, t.val.card = 3 ∧ t.val.val.map part ∈ F0 := by decide +kernel
    exact fun t ht => h ⟨t, ht⟩
  · have h : ∀ x y : upperMode, x.val ≠ y.val → Disjoint (triEdges x.val) (triEdges y.val) := by
      decide +kernel
    exact fun x hx y hy => h ⟨x, hx⟩ ⟨y, hy⟩
  · decide +kernel

theorem absorber_ok : IsAbsorber part source absorber :=
  ⟨by decide +kernel, ⟨_, lowerMode_ok⟩, ⟨_, upperMode_ok⟩⟩

theorem minimum_subdivided_claw_absorber :
    IsLeast {n : ℕ | ∃ A : Finset (Sym2 (Fin 24)), A ⊆ allowed ∧
      IsAbsorber part source A ∧ A.card = n} 36 := by
  have hCsize : core.card = 6 := by decide +kernel
  have hPsize : source.card = 24 := by decide +kernel
  refine ⟨⟨absorber, by decide +kernel, absorber_ok, by decide +kernel⟩, ?_⟩
  rintro n ⟨A, hA, habs, rfl⟩
  have hP : ∀ x y, s(x,y) ∈ source → rimPair (role x) (role y) = true := by decide +kernel
  have hrs : ∀ x y, s(x,y) ∈ allowed →
      (rimPair (role x) (role y) = true → s(x,y) ∈ source) ∧
      ¬ (role x = 1 ∧ role y = 1) ∧
      (role x = 0 → role y = 0 → s(x,y) ∈ core) := by decide +kernel
  have hb := lower_bound_from_roles part role A source habs hP
    (fun x y hxy => ⟨Bool.eq_false_iff.mpr (fun hr =>
      (disjoint_left.mp habs.1 hxy) ((hrs x y (hA hxy)).1 hr)), (hrs x y (hA hxy)).2.1⟩)
    core (fun x y hxy => (hrs x y (hA hxy)).2.2)
  rw [hPsize, hCsize] at hb
  omega

instance : DecidableRel touch := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def coreEnds (i : Fin 6) : Fin 24 × Fin 24 :=
  ![(0,1), (1,4), (0,2), (2,5), (0,3), (3,6)] i

theorem indexed_core :
    (univ : Finset (Fin 6)).image (fun i => s((coreEnds i).1,(coreEnds i).2)) = core := by
  decide +kernel

theorem touch_iff_share :
    ∀ i j : Fin 6, touch i j ↔
      (coreEnds i).1 = (coreEnds j).1 ∨ (coreEnds i).1 = (coreEnds j).2 ∨
      (coreEnds i).2 = (coreEnds j).1 ∨ (coreEnds i).2 = (coreEnds j).2 := by
  decide +kernel

instance (S : Finset (Fin 6)) : Decidable (noIsolated S) := by
  unfold noIsolated
  infer_instance

/-- Even the weaker requirement that each triple have no isolated line-graph
vertex rules out a partition of the six core edges into two triples. -/
theorem no_connected_triple_partition :
    ¬ ∃ S T : Finset (Fin 6), S.card = 3 ∧ T.card = 3 ∧
      S ∪ T = univ ∧ noIsolated S ∧ noIsolated T := by
  decide +kernel

#print axioms minimum_subdivided_claw_absorber
#print axioms no_connected_triple_partition

end PartitionedTriangleAbsorption.SignedCertificate.SubdividedClawMinimum
