/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PartitionedTriangleAbsorption.SignedCertificate.TriangleFreeCore

@[expose] public section

namespace PartitionedTriangleAbsorption.SignedCertificate.LabelledPathMinimum

open Finset TypedApplicationLinks DoubleHexagon

/-! A second labelling of the three-edge path. Its leaves force a larger absorber. -/

def absorber : Finset (Sym2 (Fin 14)) :=
  {s(0,1), s(0,12), s(1,12), s(1,2), s(1,10), s(2,10),
    s(2,3), s(2,11), s(3,11), s(3,12), s(3,13), s(12,13),
    s(5,10), s(5,12), s(10,12), s(7,11), s(7,12), s(11,12),
    s(9,10), s(9,13), s(10,13)}

def lowerMode : Finset (Finset (Fin 14)) :=
  {{0,1,12}, {1,2,10}, {2,3,11}, {3,12,13}, {5,10,12}, {7,11,12},
    {9,10,13}}

def upperMode : Finset (Finset (Fin 14)) :=
  {{0,1,4}, {0,5,12}, {1,2,6}, {1,5,10}, {1,7,12}, {2,3,8},
    {2,7,11}, {2,9,10}, {3,9,13}, {3,11,12}, {10,12,13}}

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

theorem minimum_labelled_path_absorber :
    IsLeast {n : ℕ | ∃ A : Finset (Sym2 (Fin 14)), A ⊆ allowed ∧
      IsAbsorber part source A ∧ A.card = n} 21 := by
  have hCsize : core.card = 3 := by decide +kernel
  have hPsize : source.card = 4 * core.card := by decide +kernel
  refine ⟨⟨absorber, by decide +kernel, absorber_ok, by decide +kernel⟩, ?_⟩
  rintro n ⟨A, hA, habs, rfl⟩
  have hP : ∀ x y, s(x,y) ∈ source → rimPair (role x) (role y) = true := by decide +kernel
  have hrs : ∀ x y, s(x,y) ∈ allowed →
      (rimPair (role x) (role y) = true → s(x,y) ∈ source) ∧
      ¬ (role x = 1 ∧ role y = 1) ∧
      (role x = 0 → role y = 0 → s(x,y) ∈ core) := by decide +kernel
  have hb := TriangleFreeCore.labelled_leaf_gap part role source A core habs hP
    (fun x y hxy => ⟨Bool.eq_false_iff.mpr (fun hr =>
      (disjoint_left.mp habs.1 hxy) ((hrs x y (hA hxy)).1 hr)), (hrs x y (hA hxy)).2.1⟩)
    (fun x y hxy => (hrs x y (hA hxy)).2.2) hPsize
    3 2 8 9 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  simpa [hCsize] using hb

#print axioms minimum_labelled_path_absorber

end PartitionedTriangleAbsorption.SignedCertificate.LabelledPathMinimum
