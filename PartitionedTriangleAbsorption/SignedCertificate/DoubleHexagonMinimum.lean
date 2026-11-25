/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PartitionedTriangleAbsorption.SignedCertificate.DoubleHexagonAbsorber
public import PartitionedTriangleAbsorption.SignedHinge.Groups

@[expose] public section

namespace PartitionedTriangleAbsorption.SignedCertificate.DoubleHexagon

open Finset TypedApplicationLinks

/-! Roles 0, 1 and 2 are central vertices, ears and auxiliary vertices. -/

def rimPair (i j : Fin 3) : Bool := (i == 0 && j == 1) || (i == 1 && j == 0)

def negativeCharge (i j : Fin 3) : ℤ :=
  if i == 2 && j == 2 then -2 else
  if (i == 1 && j == 2) || (i == 2 && j == 1) then 1 else 0

def positiveCharge (i j : Fin 3) : ℤ :=
  (if rimPair i j then 7 else 0) - (if i == 0 && j == 0 then 8 else 0) -
    negativeCharge i j

private theorem positive_triangle :
    ∀ i j k : Fin 3, ¬ (i = 1 ∧ j = 1) → ¬ (i = 1 ∧ k = 1) →
      ¬ (j = 1 ∧ k = 1) →
      positiveCharge i j + positiveCharge i k + positiveCharge j k ≤ 6 := by decide

private theorem negative_triangle :
    ∀ i j k : Fin 3, ¬ (i = 1 ∧ j = 1) → ¬ (i = 1 ∧ k = 1) →
      ¬ (j = 1 ∧ k = 1) → rimPair i j = false → rimPair i k = false →
      rimPair j k = false →
      negativeCharge i j + negativeCharge i k + negativeCharge j k ≤ 0 := by decide

private def edgeCharge {V : Type*} (label : V → Fin 3) (w : Fin 3 → Fin 3 → ℤ)
    (hw : ∀ x y, w x y = w y x) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun x y => w (label x) (label y), fun x y => hw (label x) (label y)⟩

private theorem triangle_charge_le {V : Type*} [DecidableEq V] {p : V → Fin 2}
    {E : Finset (Sym2 V)} {D : Finset (Finset V)} (h : IsDecomp p F0 E D)
    (w : Sym2 V → ℤ) (b : ℤ)
    (hb : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      s(x,y) ∈ E → s(x,z) ∈ E → s(y,z) ∈ E →
      w s(x,y) + w s(x,z) + w s(y,z) ≤ 3 * b) :
    ∀ t ∈ D, (∑ e ∈ triEdges t, w e) ≤ b * (triEdges t).card := by
  obtain ⟨hT, _, he⟩ := h
  have hsub : ∀ t ∈ D, triEdges t ⊆ E := fun t ht => he ▸ subset_biUnion_of_mem _ ht
  intro t ht
  have hc : (triEdges t).card = 3 := (tri_counts p (hT t ht).1 (hT t ht).2).2.2.2
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp (hT t ht).1
  rw [sum_triEdges_three _ hxy hxz hyz, hc]
  have hmem := hsub _ ht
  rw [triEdges_triple _ _ _ hxy hxz hyz] at hmem
  have := hb x y z hxy hxz hyz (hmem (by simp)) (hmem (by simp)) (hmem (by simp))
  simpa [mul_comm b] using this

private theorem decomp_charge {V : Type*} [DecidableEq V] {p : V → Fin 2}
    {E : Finset (Sym2 V)} (h : HasDecomp p F0 E) (w : Sym2 V → ℤ) (b : ℤ)
    (hb : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      s(x,y) ∈ E → s(x,z) ∈ E → s(y,z) ∈ E →
      w s(x,y) + w s(x,z) + w s(y,z) ≤ 3 * b) :
    (∑ e ∈ E, w e) ≤ b * E.card := by
  obtain ⟨D, hD⟩ := h
  rw [← hD.2.2, sum_biUnion hD.2.1, card_biUnion hD.2.1, Nat.cast_sum, Finset.mul_sum]
  exact sum_le_sum (triangle_charge_le hD w b hb)

/-- The role bound and its equality condition for the positive mode. -/
theorem role_bound_and_tightness {V : Type*} [DecidableEq V] (p : V → Fin 2)
    (r : V → Fin 3) (A P : Finset (Sym2 V)) (h : IsAbsorber p P A)
    (hP : ∀ x y, s(x,y) ∈ P → rimPair (r x) (r y) = true)
    (hA : ∀ x y, s(x,y) ∈ A → rimPair (r x) (r y) = false ∧ ¬ (r x = 1 ∧ r y = 1))
    (C : Finset (Sym2 V)) (hC : ∀ x y, s(x,y) ∈ A → r x = 0 → r y = 0 → s(x,y) ∈ C) :
    (5 : ℤ) * P.card - 8 * C.card ≤ 2 * A.card ∧
      ((5 : ℤ) * P.card - 8 * C.card = 2 * A.card →
        ∀ D, IsDecomp p F0 (A ∪ P) D → ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
          {x,y,z} ∈ D →
            positiveCharge (r x) (r y) + positiveCharge (r x) (r z) +
              positiveCharge (r y) (r z) = 6) := by
  let wp := edgeCharge r positiveCharge (by decide)
  let wn := edgeCharge r negativeCharge (by decide)
  have hNoEars (x y : V) (he : s(x,y) ∈ A ∪ P) : ¬ (r x = 1 ∧ r y = 1) := by
    rcases mem_union.mp he with ha | hp
    · exact (hA x y ha).2
    · rintro ⟨hx, hy⟩
      simpa [rimPair, hx, hy] using hP x y hp
  have hPlus (x y z : V) (hxy : s(x,y) ∈ A ∪ P) (hxz : s(x,z) ∈ A ∪ P)
      (hyz : s(y,z) ∈ A ∪ P) : wp s(x,y) + wp s(x,z) + wp s(y,z) ≤ 3 * 2 :=
    positive_triangle _ _ _ (hNoEars _ _ hxy) (hNoEars _ _ hxz) (hNoEars _ _ hyz)
  have hp := decomp_charge h.2.2 wp 2 (fun x y z _ _ _ => hPlus x y z)
  have hn := decomp_charge h.2.1 wn 0 (fun x y z _ _ _ hxy hxz hyz =>
    negative_triangle _ _ _ (hA _ _ hxy).2 (hA _ _ hxz).2 (hA _ _ hyz).2
      (hA _ _ hxy).1 (hA _ _ hxz).1 (hA _ _ hyz).1)
  have hpP : (∑ e ∈ P, wp e) = 7 * (P.card : ℤ) := by
    calc
      _ = ∑ _e ∈ P, (7 : ℤ) := by
        apply sum_congr rfl
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          exact (show ∀ i j : Fin 3, rimPair i j = true → positiveCharge i j = 7 by decide)
            _ _ (hP x y he)
      _ = _ := by simp [mul_comm]
  have hs : -(8 : ℤ) * C.card ≤ ∑ e ∈ A, (wp e + wn e) := by
    calc
      _ = ∑ e ∈ C, (-8 : ℤ) := by simp [mul_comm]
      _ = ∑ e ∈ A ∪ C, if e ∈ C then (-8 : ℤ) else 0 := by
        rw [← sum_filter, show (A ∪ C).filter (· ∈ C) = C by ext e; simp]
      _ ≤ ∑ e ∈ A ∪ C, if e ∈ A then wp e + wn e else 0 := by
        apply sum_le_sum
        intro e _
        by_cases ha : e ∈ A
        · rw [ite_eq_left ha]
          induction e using Sym2.ind with
          | _ x y =>
            change (if s(x,y) ∈ C then (-8 : ℤ) else 0) ≤
              positiveCharge (r x) (r y) + negativeCharge (r x) (r y)
            rw [positiveCharge, (hA x y ha).1]
            by_cases h0 : r x = 0 ∧ r y = 0
            · simp [h0.1, h0.2, hC x y ha h0.1 h0.2]
            · simp [h0]; split <;> decide
        · simp [ha]; split <;> decide
      _ = _ := by
        rw [← sum_filter, show (A ∪ C).filter (· ∈ A) = A by ext e; simp]
  have hp' := hp
  rw [sum_union h.1, hpP, card_union_of_disjoint h.1, Nat.cast_add] at hp'
  rw [sum_add_distrib] at hs
  refine ⟨by linarith, ?_⟩
  intro he D hD x y z hxy hxz hyz ht
  have hsum : (∑ e ∈ A ∪ P, wp e) = 2 * (A ∪ P).card := by
    rw [sum_union h.1, hpP, card_union_of_disjoint h.1, Nat.cast_add]
    linarith
  rw [← hD.2.2, sum_biUnion hD.2.1, card_biUnion hD.2.1, Nat.cast_sum, Finset.mul_sum] at hsum
  have hle := triangle_charge_le hD wp 2 (fun x y z _ _ _ => hPlus x y z)
  have htri : (∑ e ∈ triEdges ({x,y,z} : Finset V), wp e) =
      2 * (triEdges ({x,y,z} : Finset V)).card := by
    apply le_antisymm (hle _ ht)
    by_contra! hlt
    exact (ne_of_lt (sum_lt_sum hle ⟨_, ht, hlt⟩)) hsum
  have hc := (tri_counts p (hD.1 _ ht).1 (hD.1 _ ht).2).2.2.2
  rw [sum_triEdges_three _ hxy hxz hyz, hc] at htri
  exact htri

/-- A bound that depends only on the types of the edges in the two modes. -/
theorem lower_bound_from_roles {V : Type*} [DecidableEq V] (p : V → Fin 2)
    (r : V → Fin 3) (A P : Finset (Sym2 V)) (h : IsAbsorber p P A)
    (hP : ∀ x y, s(x,y) ∈ P → rimPair (r x) (r y) = true)
    (hA : ∀ x y, s(x,y) ∈ A → rimPair (r x) (r y) = false ∧ ¬ (r x = 1 ∧ r y = 1))
    (C : Finset (Sym2 V)) (hC : ∀ x y, s(x,y) ∈ A → r x = 0 → r y = 0 → s(x,y) ∈ C) :
    (5 : ℤ) * P.card - 8 * C.card ≤ 2 * A.card :=
  (role_bound_and_tightness p r A P h hP hA C hC).1

def hostRole (m : ℕ) : HV m → Fin 3
  | .inl i => if i.val < 3 then 0 else 1
  | .inr _ => 2

private theorem root_role_facts : ∀ x y : Fin 9,
    (s(x,y) ∈ Pc → rimPair (hostRole 0 (.inl x)) (hostRole 0 (.inl y)) = true) ∧
    (s(x,y) ∈ Pc ∪ tc →
      (rimPair (hostRole 0 (.inl x)) (hostRole 0 (.inl y)) = true → s(x,y) ∈ Pc) ∧
      ¬ (hostRole 0 (.inl x) = 1 ∧ hostRole 0 (.inl y) = 1) ∧
      (hostRole 0 (.inl x) = 0 → hostRole 0 (.inl y) = 0 → s(x,y) ∈ tc)) := by decide

theorem absorber_card_ge_eighteen (m : ℕ) (A : Finset (Sym2 (HV m)))
    (hA : A ⊆ (host m).edgeFinset) (h : IsAbsorber (part m) (src m) A) :
    18 ≤ A.card := by
  have hp : ∀ x y, s(x,y) ∈ src m → rimPair (hostRole m x) (hostRole m y) = true := by
    intro x y he
    obtain ⟨e, hed, hm⟩ := mem_map.mp he
    induction e using Sym2.ind with
    | _ a b =>
      change s((Sum.inl a : HV m), Sum.inl b) = s(x,y) at hm
      rcases Sym2.eq_iff.mp hm with ⟨hx,hy⟩ | ⟨hy,hx⟩
      · rw [← hx, ← hy]
        exact (root_role_facts a b).1 hed
      · rw [← hx, ← hy]
        exact (root_role_facts b a).1 (by simpa [Sym2.eq_swap] using hed)
  have ha : ∀ x y, s(x,y) ∈ A →
      rimPair (hostRole m x) (hostRole m y) = false ∧ ¬ (hostRole m x = 1 ∧ hostRole m y = 1) := by
    intro x y he
    cases x <;> cases y
    case inl.inl x y =>
      have hxy := SimpleGraph.mem_edgeFinset.mp (hA he)
      rw [SimpleGraph.mem_edgeSet] at hxy
      obtain ⟨hr, hn, _⟩ := (root_role_facts x y).2 hxy
      refine ⟨Bool.eq_false_iff.mpr (fun hh => ?_), hn⟩
      exact (Finset.disjoint_left.mp h.1 he) (mem_map_of_mem _ (hr hh))
    all_goals simp [hostRole, rimPair]
  have hc : ∀ x y, s(x,y) ∈ A → hostRole m x = 0 → hostRole m y = 0 →
      s(x,y) ∈ tc.map (rootEdgeEmb m) := by
    intro x y he hx hy
    cases x <;> cases y
    case inl.inl x y =>
      have hxy := SimpleGraph.mem_edgeFinset.mp (hA he)
      rw [SimpleGraph.mem_edgeSet] at hxy
      exact mem_map_of_mem _ ((root_role_facts x y).2 hxy |>.2.2 hx hy)
    all_goals simp [hostRole] at hx hy
  have hb := lower_bound_from_roles _ _ _ _ h hp ha _ hc
  have hP : (src m).card = 12 := by rw [src, card_map]; decide
  have hC : (tc.map (rootEdgeEmb m)).card = 3 := by rw [card_map]; decide
  rw [hP, hC] at hb
  omega

def A18 : Finset (Sym2 (Fin 15)) :=
  {s(0,1), s(1,2), s(0,2), s(9,10), s(9,13), s(10,13),
    s(6,9), s(6,10), s(7,10), s(7,13), s(8,9), s(8,13),
    s(1,9), s(2,9), s(0,10), s(1,10), s(0,13), s(2,13)}

def minus18 : Finset (Finset (Fin 15)) :=
  {{6,9,10}, {7,10,13}, {8,9,13}, {1,2,9}, {0,1,10}, {0,2,13}}

def plus18 : Finset (Finset (Fin 15)) :=
  {{0,1,3}, {1,2,4}, {0,2,5}, {0,6,10}, {1,6,9}, {1,7,10},
    {2,7,13}, {2,8,9}, {0,8,13}, {9,10,13}}

private theorem minus18_ok : IsDecomp partW F0 A18 minus18 := by
  refine ⟨?_, pairwiseDisjoint_of_forall ?_, ?_⟩
  · intro t ht
    simp only [minus18, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by unfold partW F0; decide⟩
  · intro x hx y hy hne
    simp only [minus18, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [triEdges_triple, ne_eq, Fin.reduceEq, not_false_eq_true]; decide +kernel)
  · simp only [minus18, biUnion_insert, triEdges_triple, ne_eq, Fin.reduceEq, not_false_eq_true]
    unfold A18
    decide +kernel

private theorem plus18_ok : IsDecomp partW F0 (A18 ∪ PW) plus18 := by
  refine ⟨?_, pairwiseDisjoint_of_forall ?_, ?_⟩
  · intro t ht
    simp only [plus18, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by unfold partW F0; decide⟩
  · intro x hx y hy hne
    simp only [plus18, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [triEdges_triple, ne_eq, Fin.reduceEq, not_false_eq_true]; decide +kernel)
  · simp only [plus18, biUnion_insert, triEdges_triple, ne_eq, Fin.reduceEq, not_false_eq_true]
    unfold A18 PW
    decide +kernel

private theorem A18_legal : ∀ x y : Fin 15, s(x,y) ∈ A18 →
    (∀ (hx : x.val < 9) (hy : y.val < 9), s((⟨x.val,hx⟩ : Fin 9),⟨y.val,hy⟩) ∈ Pc ∪ tc) ∧
    (9 ≤ x.val → 9 ≤ y.val → bulkClass x ≠ bulkClass y) := by
  unfold A18 Pc tc bulkClass
  decide +kernel

theorem exists_absorber_eighteen (m : ℕ) (hm : 2 ≤ m) :
    ∃ A : Finset (Sym2 (HV m)), A ⊆ (host m).edgeFinset ∧
      IsAbsorber (part m) (src m) A ∧ A.card = 18 := by
  let f := edgeEmb (gemb m hm)
  have hd : Disjoint A18 PW := by unfold A18 PW; decide +kernel
  have hs : A18.card = 18 := by unfold A18; decide +kernel
  refine ⟨A18.map f, ?_, ?_, by simpa only [card_map] using hs⟩
  · intro e he
    obtain ⟨d, hd, rfl⟩ := mem_map.mp he
    induction d using Sym2.ind with
    | _ x y =>
      change s(gemb m hm x,gemb m hm y) ∈ (host m).edgeFinset
      rw [SimpleGraph.mem_edgeFinset]
      change hAdj m (gmap m hm x) (gmap m hm y)
      unfold gmap
      by_cases hx : x.val < 9 <;> by_cases hy : y.val < 9 <;>
        simp only [hx, hy, dite_true, dite_false]
      · exact (A18_legal x y hd).1 hx hy
      · trivial
      · trivial
      · exact (A18_legal x y hd).2 (by omega) (by omega)
  · rw [← src_gemb m hm]
    refine ⟨(disjoint_map _).mpr hd, hasDecomp_map _ (part_gemb m hm) ⟨_, minus18_ok⟩, ?_⟩
    rw [← map_union]
    exact hasDecomp_map _ (part_gemb m hm) ⟨_, plus18_ok⟩

theorem minimum_absorber_size (m : ℕ) (hm : 2 ≤ m) :
    IsLeast {n : ℕ | ∃ A : Finset (Sym2 (HV m)), A ⊆ (host m).edgeFinset ∧
      IsAbsorber (part m) (src m) A ∧ A.card = n} 18 := by
  refine ⟨exists_absorber_eighteen m hm, ?_⟩
  rintro n ⟨A, hA, h, rfl⟩
  exact absorber_card_ge_eighteen m A hA h

/-- Copies may share vertices. Their two-mode edge sets must be disjoint. -/
theorem assemble_eighteen {V : Type*} [DecidableEq V] (p : V → Fin 2) (k : ℕ)
    (f : Fin k → Fin 15 ↪ V) (hp : ∀ i x, p (f i x) = partW x)
    (hdis : Pairwise fun i j => Disjoint ((A18 ∪ PW).map (edgeEmb (f i)))
      ((A18 ∪ PW).map (edgeEmb (f j)))) :
    let A := univ.biUnion (fun i => A18.map (edgeEmb (f i)))
    let P := univ.biUnion (fun i => PW.map (edgeEmb (f i)))
    IsAbsorber p P A ∧ A.card = 18 * k ∧ P.card = 12 * k := by
  classical
  let a (i : Fin k) := A18.map (edgeEmb (f i))
  let q (i : Fin k) := PW.map (edgeEmb (f i))
  change IsAbsorber p (univ.biUnion q) (univ.biUnion a) ∧
    (univ.biUnion a).card = 18 * k ∧ (univ.biUnion q).card = 12 * k
  have hab (i : Fin k) : a i ∪ q i = (A18 ∪ PW).map (edgeEmb (f i)) := by
    simp only [a, q, map_union]
  have hd : Pairwise fun i j => Disjoint (a i ∪ q i) (a j ∪ q j) := by
    intro i j hij
    simpa only [hab] using hdis hij
  have ha : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint a := by
    intro i _ j _ hij
    exact (hd hij).mono subset_union_left subset_union_left
  have hq : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint q := by
    intro i _ j _ hij
    exact (hd hij).mono subset_union_right subset_union_right
  have hAcard : A18.card = 18 := by unfold A18; decide +kernel
  have hPcard : PW.card = 12 := by unfold PW; decide +kernel
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [disjoint_biUnion_left]
    intro i _
    rw [disjoint_biUnion_right]
    intro j _
    by_cases hij : i = j
    · subst j
      exact (disjoint_map _).mpr (by unfold A18 PW; decide +kernel)
    · exact (hd hij).mono subset_union_left subset_union_right
  · exact SignedHinge.hasDecomp_biUnion _ _ (fun i _ =>
      hasDecomp_map _ (hp i) ⟨_, minus18_ok⟩) ha
  · have hu : univ.biUnion a ∪ univ.biUnion q =
        univ.biUnion (fun i => a i ∪ q i) := by
      ext e
      simp [mem_biUnion, exists_or]
    rw [hu]
    refine SignedHinge.hasDecomp_biUnion _ _ (fun i _ => ?_) (fun i _ j _ hij => hd hij)
    rw [hab]
    exact hasDecomp_map _ (hp i) ⟨_, plus18_ok⟩
  · rw [card_biUnion]
    · simp [a, hAcard, Nat.mul_comm]
    · exact fun i _ j _ hij => ha (by simp) (by simp) hij
  · rw [card_biUnion]
    · simp [q, hPcard, Nat.mul_comm]
    · exact fun i _ j _ hij => hq (by simp) (by simp) hij

#print axioms lower_bound_from_roles
#print axioms minimum_absorber_size
#print axioms assemble_eighteen

end PartitionedTriangleAbsorption.SignedCertificate.DoubleHexagon
