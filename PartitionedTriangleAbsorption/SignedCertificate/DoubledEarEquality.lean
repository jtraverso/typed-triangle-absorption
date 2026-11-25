/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PartitionedTriangleAbsorption.SignedCertificate.DoubleHexagonMinimum
public import PartitionedTriangleAbsorption.SignedCertificate.DoubledEarsData

@[expose] public section

namespace PartitionedTriangleAbsorption.SignedCertificate.DoubledEarEquality

open Finset TypedApplicationLinks
open DoubleHexagon (triEdges_triple)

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

private def scale (tight : Bool) : ℤ := if tight then 2 else 1

private def negWeight (tight : Bool) (e : Sym2 (Fin 3)) : ℤ :=
  if e = s(0,0) then -2 else if e = s(0,2) then 1 else
  if e = s(1,2) then scale tight else if e = s(2,2) then -2 * scale tight else 0

private def posWeight (tight : Bool) (e : Sym2 (Fin 3)) : ℤ :=
  (if e = s(0,1) then 7 * scale tight + 1 else 0) -
    (if e = s(0,0) then 8 * scale tight + 4 else 0) - negWeight tight e

private theorem pos_table : ∀ (tight : Bool) (x y z : Fin 3),
    s(x,y) ≠ s(1,1) → s(x,z) ≠ s(1,1) → s(y,z) ≠ s(1,1) →
    let q := posWeight tight s(x,y) + posWeight tight s(x,z) + posWeight tight s(y,z)
    q ≤ 6 * scale tight ∧ (q = 6 * scale tight ↔
      ({x,y,z} : Multiset (Fin 3)) = {0,0,1} ∨
      ({x,y,z} : Multiset (Fin 3)) = {0,1,2} ∨ ({x,y,z} : Multiset (Fin 3)) = {2,2,2}) := by
  decide

private theorem neg_table : ∀ (tight : Bool) (x y z : Fin 3),
    s(x,y) ≠ s(1,1) → s(x,z) ≠ s(1,1) → s(y,z) ≠ s(1,1) →
    s(x,y) ≠ s(0,1) → s(x,z) ≠ s(0,1) → s(y,z) ≠ s(0,1) →
    let q := negWeight tight s(x,y) + negWeight tight s(x,z) + negWeight tight s(y,z)
    q ≤ 0 ∧ (q = 0 ↔
      ({x,y,z} : Multiset (Fin 3)) = {0,0,2} ∨ ({x,y,z} : Multiset (Fin 3)) = {1,2,2} ∨
      (tight = false ∧ ({x,y,z} : Multiset (Fin 3)) = {0,2,2})) := by
  decide

private theorem mode_charge {p : V → Fin 2} {E : Finset (Sym2 V)} {D : Finset (Finset V)}
    (hD : IsDecomp p F0 E D) (w : Sym2 V → ℤ) (b : ℤ) (good : Finset V → Prop)
    (hlocal : ∀ t ∈ D, let q := ∑ e ∈ triEdges t, w e
      q ≤ 3 * b ∧ (q = 3 * b ↔ good t)) :
    let q := ∑ e ∈ E, w e
    q ≤ b * E.card ∧ (q = b * E.card ↔ ∀ t ∈ D, good t) := by
  dsimp only
  rw [← hD.2.2, sum_biUnion hD.2.1, card_biUnion hD.2.1, Nat.cast_sum, Finset.mul_sum]
  have hbound (t : Finset V) (ht : t ∈ D) : ∑ e ∈ triEdges t, w e ≤ b * (triEdges t).card := by
    rw [(tri_counts p (hD.1 t ht).1 (hD.1 t ht).2).2.2.2]
    simpa [mul_comm b] using (hlocal t ht).1
  refine ⟨sum_le_sum hbound, (Finset.sum_eq_sum_iff_of_le hbound).trans ?_⟩
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [(tri_counts p (hD.1 t ht).1 (hD.1 t ht).2).2.2.2]
  simpa [mul_comm b] using (hlocal t ht).2

private theorem positive_mode (tight : Bool) {p : V → Fin 2} (r : V → Fin 3)
    {E : Finset (Sym2 V)} {D : Finset (Finset V)} (hD : IsDecomp p F0 E D)
    (hee : ∀ e ∈ E, e.map r ≠ s(1,1)) :
    let q := ∑ e ∈ E, posWeight tight (e.map r)
    q ≤ (2 * scale tight) * E.card ∧ (q = (2 * scale tight) * E.card ↔ ∀ t ∈ D, Positive r t) := by
  apply mode_charge hD
  intro t ht
  have hsub : triEdges t ⊆ E := hD.2.2 ▸ subset_biUnion_of_mem _ ht
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp (hD.1 t ht).1
  rw [triEdges_triple _ _ _ hxy hxz hyz] at hsub
  simp only [sum_triEdges_three _ hxy hxz hyz, Positive, shape, map_three _ hxy hxz hyz,
    Sym2.map_mk]
  have hm : 3 * (2 * scale tight) = 6 * scale tight := by ring
  rw [hm]
  exact pos_table tight _ _ _ (hee s(x,y) (hsub (by simp))) (hee s(x,z) (hsub (by simp)))
    (hee s(y,z) (hsub (by simp)))

private theorem negative_mode (tight : Bool) {p : V → Fin 2} (r : V → Fin 3)
    {E : Finset (Sym2 V)} {D : Finset (Finset V)} (hD : IsDecomp p F0 E D)
    (hee : ∀ e ∈ E, e.map r ≠ s(1,1)) (hr : ∀ e ∈ E, ¬ rim r e) :
    let q := ∑ e ∈ E, negWeight tight (e.map r)
    q ≤ 0 ∧ (q = 0 ↔ ∀ t ∈ D, Negative r t ∨ (tight = false ∧ shape r t = {0,2,2})) := by
  simpa using (mode_charge hD (fun e => negWeight tight (e.map r)) 0 (fun t => Negative r t ∨ (tight = false ∧ shape r t = {0,2,2})) (by
    intro t ht
    have hsub : triEdges t ⊆ E := hD.2.2 ▸ subset_biUnion_of_mem _ ht
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp (hD.1 t ht).1
    rw [triEdges_triple _ _ _ hxy hxz hyz] at hsub
    simp only [sum_triEdges_three _ hxy hxz hyz, Negative, shape, map_three _ hxy hxz hyz,
      Sym2.map_mk]
    rw [or_assoc]
    exact neg_table tight _ _ _ (hee s(x,y) (hsub (by simp))) (hee s(x,z) (hsub (by simp)))
      (hee s(y,z) (hsub (by simp))) (hr s(x,y) (hsub (by simp)))
      (hr s(x,z) (hsub (by simp))) (hr s(y,z) (hsub (by simp)))))

private theorem sum_weights (tight : Bool) (r : V → Fin 3) (A P C : Finset (Sym2 V))
    (hrA : ∀ e ∈ A, ¬ rim r e) (hrP : ∀ e ∈ P, rim r e)
    (hc : A.filter (centre r) = C) (hd : Disjoint A P) :
    (∑ e ∈ A ∪ P, posWeight tight (e.map r)) + ∑ e ∈ A, negWeight tight (e.map r) =
      (7 * scale tight + 1) * (P.card : ℤ) - (8 * scale tight + 4) * C.card := by
  have hp : (∑ e ∈ P, posWeight tight (e.map r)) = (7 * scale tight + 1) * (P.card : ℤ) := by
    calc
      _ = ∑ _e ∈ P, (7 * scale tight + 1) := by
        apply sum_congr rfl
        intro e he
        have hh : e.map r = s(0,1) := hrP e he
        rw [hh]
        cases tight <;> decide
      _ = _ := by simp [mul_comm]
  have ha (e : Sym2 V) (he : e ∈ A) :
      posWeight tight (e.map r) + negWeight tight (e.map r) = if centre r e then -(8 * scale tight + 4) else 0 := by
    have hh : e.map r ≠ s(0,1) := hrA e he
    by_cases h : e.map r = s(0,0) <;> simp [posWeight, centre, hh, h]
  rw [sum_union hd, hp, add_right_comm, ← sum_add_distrib]
  have hs : (∑ e ∈ A, (posWeight tight (e.map r) + negWeight tight (e.map r))) =
      (∑ e ∈ A, if centre r e then -(8 * scale tight + 4) else 0) := sum_congr rfl ha
  rw [hs]
  rw [← sum_filter, hc]
  simp
  ring

/-- Charging both modes bounds the cost in terms of the core edges actually used. -/
theorem core_sensitive_bound (p : V → Fin 2) (r : V → Fin 3)
    (A P : Finset (Sym2 V)) (habs : IsAbsorber p P A)
    (hP : ∀ e ∈ P, rim r e)
    (hA : ∀ e ∈ A, ¬ rim r e ∧ e.map r ≠ s(1,1))
    (m : ℕ) (hsize : P.card = 4 * m) :
    12 * m ≤ A.card + 6 * (A.filter (centre r)).card := by
  obtain ⟨D, hD⟩ := habs.2.2
  obtain ⟨N, hN⟩ := habs.2.1
  have hrim (e : Sym2 V) (he : e ∈ P) : e.map r ≠ s(1,1) := by
    have hp : e.map r = s(0,1) := hP e he
    rw [hp]
    decide
  have hp := (positive_mode false r hD (fun e he => (mem_union.mp he).elim
    (fun ha => (hA e ha).2) (hrim e))).1
  have hn := (negative_mode false r hN (fun e he => (hA e he).2) (fun e he => (hA e he).1)).1
  have hsum := sum_weights false r A P (A.filter (centre r))
    (fun e he => (hA e he).1) hP rfl habs.1
  rw [card_union_of_disjoint habs.1, Nat.cast_add] at hp
  simp only [scale, Bool.false_eq_true, ite_false, Int.reduceMul, Int.reduceAdd] at hp hsum
  omega

/-- If no absorber edge joins two protected vertices, protecting every
centre forces a cost of at least twelve edges per core edge. -/
theorem protected_centres_bound (p : V → Fin 2) (r : V → Fin 3)
    (A P : Finset (Sym2 V)) (habs : IsAbsorber p P A)
    (hP : ∀ e ∈ P, rim r e)
    (hA : ∀ e ∈ A, ¬ rim r e ∧ e.map r ≠ s(1,1))
    (Z : Set V) (hZ : ∀ x, r x = 0 → x ∈ Z)
    (hProtect : ∀ x y, s(x,y) ∈ A → ¬ (x ∈ Z ∧ y ∈ Z))
    (m : ℕ) (hsize : P.card = 4 * m) : 12 * m ≤ A.card := by
  have he : A.filter (centre r) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hm, hr⟩ := mem_filter.mp he
      have hh := (show ∀ i j : Fin 3, s(i,j) = s(0,0) → i = 0 ∧ j = 0 by decide)
        (r x) (r y) hr
      exact hProtect x y hm ⟨hZ x hh.1, hZ y hh.2⟩
  simpa [he] using core_sensitive_bound p r A P habs hP hA m hsize

/-- The exact-bound criterion on the common edge inventory of the two
typed packings. All sizes and physical support refer to the same host. -/
theorem optimum_iff_routing_modes (p : V → Fin 2) (r : V → Fin 3)
    (H C P : Finset (Sym2 V))
    (hP : ∀ e ∈ P, rim r e) (hPH : P ⊆ H)
    (hH : ∀ e ∈ H, e.map r ≠ s(1,1) ∧
      (rim r e → e ∈ P) ∧ (centre r e → e ∈ C))
    (hsize : P.card = 4 * C.card) :
    (∃ A, A ⊆ H ∧ IsAbsorber p P A ∧ A.card = 6 * C.card) ↔ HasRoutingModes p r H C P := by
  classical
  constructor
  · rintro ⟨A, hA, habs, hcard⟩
    have hrA (e : Sym2 V) (he : e ∈ A) : ¬ rim r e :=
      fun hr => disjoint_left.mp habs.1 he ((hH e (hA he)).2.1 hr)
    have hsub : A.filter (centre r) ⊆ C := by
      intro e he
      obtain ⟨ha,hc⟩ := mem_filter.mp he
      exact (hH e (hA ha)).2.2 hc
    have hh := core_sensitive_bound p r A P habs hP
      (fun e he => ⟨hrA e he, (hH e (hA he)).1⟩) C.card hsize
    have hc : A.filter (centre r) = C :=
      eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨D,hD⟩ := habs.2.2
    obtain ⟨N,hN⟩ := habs.2.1
    have hrim (e : Sym2 V) (he : e ∈ P) : e.map r ≠ s(1,1) := by
      have hp : e.map r = s(0,1) := hP e he
      rw [hp]
      decide
    have hp := positive_mode true r hD (fun e he => (mem_union.mp he).elim
      (fun ha => (hH e (hA ha)).1) (hrim e))
    have hn := negative_mode true r hN (fun e he => (hH e (hA he)).1) hrA
    have hsum := sum_weights true r A P C hrA hP hc habs.1
    have hUnion : ((A ∪ P).card : ℤ) = (A.card : ℤ) + P.card := by
      rw [card_union_of_disjoint habs.1, Nat.cast_add]
    simp only [scale, ite_true, Int.reduceMul, Int.reduceAdd] at hp hsum
    have hDp := hp.2.mp (by omega)
    have hNp := fun t ht => (hn.2.mp (by omega) t ht).resolve_right (by simp)
    have hDE : unionEdges D = A ∪ P := hD.2.2
    have hNE : unionEdges N = A := hN.2.2
    refine ⟨D,N,hDE.symm ▸ hD,hNE.symm ▸ hN, ?_, hDp,hNp, ?_, ?_, ?_⟩
    · rw [hDE]
      intro e he
      rcases mem_union.mp he with ha | hp
      · exact hA ha
      · exact hPH hp
    · rw [hNE]
      exact hc
    · rw [hDE]
      ext e
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨ha | hp, hr⟩
        · exact (hrA e ha hr).elim
        · exact hp
      · exact fun hp => ⟨Or.inr hp,hP e hp⟩
    · rw [hDE,hNE]
      ext e
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨ha | hp, hr⟩
        · exact ha
        · exact (hr (hP e hp)).elim
      · exact fun ha => ⟨Or.inl ha,hrA e ha⟩
  · rintro ⟨D,N,hD,hN,hDH,hDp,hNp,hc,hr,ha⟩
    let A := unionEdges N
    have hmem (e : Sym2 V) (he : e ∈ A) : e ∈ unionEdges D ∧ ¬ rim r e := by
      change e ∈ unionEdges N at he
      rw [← ha] at he
      exact mem_filter.mp he
    have hA : A ⊆ H := fun e he => hDH (hmem e he).1
    have hrA (e : Sym2 V) (he : e ∈ A) : ¬ rim r e := (hmem e he).2
    have hd : Disjoint A P := disjoint_left.mpr fun e he hp => hrA e he (hP e hp)
    have hu : unionEdges D = A ∪ P := by
      change unionEdges D = unionEdges N ∪ P
      rw [← hr, ← ha, union_comm, filter_union_filter_not_eq]
    have hp := positive_mode true r hD (fun e he => (hH e (hDH he)).1)
    have hn := negative_mode true r hN (fun e he => (hH e (hA he)).1) hrA
    have hp' := hp.2.mpr hDp
    have hn' := hn.2.mpr (fun t ht => Or.inl (hNp t ht))
    rw [hu] at hp'
    have hsum := sum_weights true r A P C hrA hP hc hd
    rw [hp', hn', add_zero] at hsum
    simp only [scale, ite_true, Int.reduceMul, Int.reduceAdd] at hsum
    have hUnion : ((A ∪ P).card : ℤ) = (A.card : ℤ) + P.card := by
      rw [card_union_of_disjoint hd, Nat.cast_add]
    refine ⟨A,hA,⟨hd,⟨N,hN⟩,⟨D,hu ▸ hD⟩⟩, ?_⟩
    omega

/-- At each centre, the two packings have exactly the same auxiliary neighbours. -/
theorem spoke_mem_iff {r : V → Fin 3} {D N : Finset (Finset V)} {u w : V}
    (hu : r u = 0) (hw : r w = 2)
    (h : (unionEdges D).filter (fun e => ¬ rim r e) = unionEdges N) :
    s(u,w) ∈ unionEdges D ↔ s(u,w) ∈ unionEdges N := by
  have hr : ¬ rim r s(u,w) := by
    simp only [rim, Sym2.map_mk, hu, hw]
    decide
  rw [← h, mem_filter]
  exact (and_iff_left hr).symm

/-- The optimal absorber supplies either mode of the Paper II interface
when the return set is decomposable and disjoint from the host. -/
theorem twoMode_of_routing_modes (p : V → Fin 2) (r : V → Fin 3)
    (H C P Q : Finset (Sym2 V)) (hP : ∀ e ∈ P, rim r e) (hPH : P ⊆ H)
    (hH : ∀ e ∈ H, e.map r ≠ s(1,1) ∧
      (rim r e → e ∈ P) ∧ (centre r e → e ∈ C))
    (hsize : P.card = 4 * C.card) (hr : HasRoutingModes p r H C P)
    (hQ : HasDecomp p F0 Q) (hQH : Disjoint Q H) :
    ∃ A, A ⊆ H ∧ IsTwoMode p P A Q ∧ A.card = 6 * C.card := by
  obtain ⟨A, hA, habs, hcard⟩ := (optimum_iff_routing_modes p r H C P hP hPH hH hsize).2 hr
  exact ⟨A, hA, twoMode_of_absorber habs hQ (hQH.mono_right (union_subset hA hPH)), hcard⟩

#print axioms optimum_iff_routing_modes
#print axioms twoMode_of_routing_modes
#print axioms core_sensitive_bound
#print axioms protected_centres_bound

end PartitionedTriangleAbsorption.SignedCertificate.DoubledEarEquality
