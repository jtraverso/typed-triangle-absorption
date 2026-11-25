/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PartitionedTriangleAbsorption.SignedCertificate.DoubleHexagonMinimum
public import PartitionedTriangleAbsorption.SignedCertificate.DoubledEarsData
public import PartitionedTriangleAbsorption.PackingRestriction

@[expose] public section

namespace PartitionedTriangleAbsorption.SignedCertificate.TriangleFreeCore

open Finset TypedApplicationLinks DoubleHexagon

/-! The core is the path 0–1–2–3. Vertices 4–6 are auxiliary and 7–12 are ears. -/

def absorber : Finset (Sym2 (Fin 13)) :=
  {s(0,1), s(0,4), s(1,4), s(1,2), s(1,5), s(2,5), s(2,3), s(2,6), s(3,6),
   s(4,7), s(5,7), s(4,5), s(4,8), s(6,8), s(4,6), s(5,9), s(6,9), s(5,6)}

def lowerMode : Finset (Finset (Fin 13)) :=
  {{0,1,4}, {1,2,5}, {2,3,6}, {7,4,5}, {8,4,6}, {9,5,6}}

def upperMode : Finset (Finset (Fin 13)) :=
  {{0,1,10}, {1,2,11}, {2,3,12}, {0,7,4}, {1,7,5}, {1,8,4},
   {2,8,6}, {2,9,5}, {3,9,6}, {4,5,6}}

theorem core_triangle_free : ∀ x y z : Fin 13,
    s(x,y) ∈ core → s(x,z) ∈ core → s(y,z) ∈ core → False := by
  unfold core
  decide +kernel

private theorem lowerMode_ok : IsDecomp part F0 absorber lowerMode := by
  refine ⟨?_, pairwiseDisjoint_of_forall ?_, ?_⟩
  · intro t ht
    simp only [lowerMode, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by unfold part F0; decide⟩
  · intro x hx y hy hne
    simp only [lowerMode, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [triEdges_triple, ne_eq, Fin.reduceEq, not_false_eq_true]; decide +kernel)
  · simp only [lowerMode, biUnion_insert, triEdges_triple, ne_eq, Fin.reduceEq, not_false_eq_true]
    unfold absorber
    decide +kernel

private theorem upperMode_ok : IsDecomp part F0 (absorber ∪ source) upperMode := by
  refine ⟨?_, pairwiseDisjoint_of_forall ?_, ?_⟩
  · intro t ht
    simp only [upperMode, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by unfold part F0; decide⟩
  · intro x hx y hy hne
    simp only [upperMode, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [triEdges_triple, ne_eq, Fin.reduceEq, not_false_eq_true]; decide +kernel)
  · simp only [upperMode, biUnion_insert, triEdges_triple, ne_eq, Fin.reduceEq, not_false_eq_true]
    unfold absorber source
    decide +kernel

theorem absorber_ok : IsAbsorber part source absorber :=
  ⟨by unfold absorber source; decide +kernel, ⟨_, lowerMode_ok⟩, ⟨_, upperMode_ok⟩⟩

/-- Path blocks can share endpoints. The assembly only requires their mode
edge sets to be disjoint and their labels to agree on shared vertices. -/
theorem assemble_path_blocks {V : Type*} [DecidableEq V] (p : V → Fin 2) (k : ℕ)
    (f : Fin k → Fin 13 ↪ V) (hp : ∀ i x, p (f i x) = part x)
    (hdis : Pairwise fun i j => Disjoint ((absorber ∪ source).map (edgeEmb (f i)))
      ((absorber ∪ source).map (edgeEmb (f j)))) :
    let A := univ.biUnion (fun i => absorber.map (edgeEmb (f i)))
    let P := univ.biUnion (fun i => source.map (edgeEmb (f i)))
    IsAbsorber p P A ∧ A.card = 18 * k ∧ P.card = 12 * k := by
  classical
  let a (i : Fin k) := absorber.map (edgeEmb (f i))
  let q (i : Fin k) := source.map (edgeEmb (f i))
  change IsAbsorber p (univ.biUnion q) (univ.biUnion a) ∧
    (univ.biUnion a).card = 18 * k ∧ (univ.biUnion q).card = 12 * k
  have hab (i : Fin k) : a i ∪ q i = (absorber ∪ source).map (edgeEmb (f i)) := by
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
  have hAcard : absorber.card = 18 := by unfold absorber; decide +kernel
  have hPcard : source.card = 12 := by unfold source; decide +kernel
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [disjoint_biUnion_left]
    intro i _
    rw [disjoint_biUnion_right]
    intro j _
    by_cases hij : i = j
    · subst j
      exact (disjoint_map _).mpr absorber_ok.1
    · exact (hd hij).mono subset_union_left subset_union_right
  · exact SignedHinge.hasDecomp_biUnion _ _ (fun i _ =>
      hasDecomp_map _ (hp i) absorber_ok.2.1) ha
  · have hu : univ.biUnion a ∪ univ.biUnion q =
        univ.biUnion (fun i => a i ∪ q i) := by
      ext e
      simp [mem_biUnion, exists_or]
    rw [hu]
    refine SignedHinge.hasDecomp_biUnion _ _ (fun i _ => ?_) (fun i _ j _ hij => hd hij)
    rw [hab]
    exact hasDecomp_map _ (hp i) absorber_ok.2.2
  · rw [card_biUnion]
    · simp [a, hAcard, Nat.mul_comm]
    · exact fun i _ j _ hij => ha (by simp) (by simp) hij
  · rw [card_biUnion]
    · simp [q, hPcard, Nat.mul_comm]
    · exact fun i _ j _ hij => hq (by simp) (by simp) hij

theorem minimum_path_absorber :
    IsLeast {n : ℕ | ∃ A : Finset (Sym2 (Fin 13)), A ⊆ allowed ∧
      IsAbsorber part source A ∧ A.card = n} (6 * core.card) := by
  have hCsize : core.card = 3 := by unfold core; decide +kernel
  have hPsize : source.card = 12 := by unfold source; decide +kernel
  refine ⟨⟨absorber, by unfold allowed absorber source core role; decide +kernel,
    absorber_ok, by rw [hCsize]; unfold absorber; decide +kernel⟩, ?_⟩
  rintro n ⟨A, hA, habs, rfl⟩
  have hP : ∀ x y, s(x,y) ∈ source → rimPair (role x) (role y) = true := by
    unfold source role rimPair
    decide +kernel
  have hrs : ∀ x y, s(x,y) ∈ allowed →
      (rimPair (role x) (role y) = true → s(x,y) ∈ source) ∧
      ¬ (role x = 1 ∧ role y = 1) ∧
      (role x = 0 → role y = 0 → s(x,y) ∈ core) := by
    unfold allowed source role core rimPair
    decide +kernel
  have hb := lower_bound_from_roles part role A source habs hP
    (fun x y hxy => ⟨Bool.eq_false_iff.mpr (fun hr =>
      (disjoint_left.mp habs.1 hxy) ((hrs x y (hA hxy)).1 hr)), (hrs x y (hA hxy)).2.1⟩)
    core (fun x y hxy => (hrs x y (hA hxy)).2.2)
  rw [hPsize, hCsize] at hb
  omega

private theorem triangle_on_edge {V : Type*} [DecidableEq V] {p : V → Fin 2}
    {E : Finset (Sym2 V)} {D : Finset (Finset V)} (hD : IsDecomp p F0 E D)
    {x y : V} (hxy : x ≠ y) (he : s(x,y) ∈ E) :
    ∃ z, x ≠ z ∧ y ≠ z ∧ ({x,y,z} : Finset V) ∈ D := by
  rw [← hD.2.2] at he
  obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
  obtain ⟨z, hxz, hyz, rfl⟩ :=
    PackingRestriction.exists_third (hD.1 t ht).1 hxy het
  exact ⟨z, hxz, hyz, ht⟩

private theorem triangle_sides_in_mode {V : Type*} [DecidableEq V] {p : V → Fin 2}
    {E : Finset (Sym2 V)} {D : Finset (Finset V)} (hD : IsDecomp p F0 E D)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : ({x,y,z} : Finset V) ∈ D) : s(x,y) ∈ E ∧ s(x,z) ∈ E ∧ s(y,z) ∈ E := by
  have hh : triEdges ({x,y,z} : Finset V) ⊆ E := hD.2.2 ▸ subset_biUnion_of_mem _ ht
  rw [triEdges_triple _ _ _ hxy hxz hyz] at hh
  exact ⟨hh (by simp), hh (by simp), hh (by simp)⟩

/-- Equality at the leaf forces two distinct split ears and one shared auxiliary. -/
private theorem leaf_role_gap {V : Type*} [DecidableEq V] (p : V → Fin 2)
    (r : V → Fin 3) (P A C : Finset (Sym2 V)) (h : IsAbsorber p P A)
    (hP : ∀ x y, s(x,y) ∈ P → rimPair (r x) (r y) = true)
    (hA : ∀ x y, s(x,y) ∈ A → rimPair (r x) (r y) = false ∧ ¬ (r x = 1 ∧ r y = 1))
    (hC : ∀ x y, s(x,y) ∈ A → r x = 0 → r y = 0 → s(x,y) ∈ C)
    (hsize : P.card = 4 * C.card)
    (u v : V) (huv : u ≠ v) (ru : r u = 0) (rv : r v = 0)
    (huvC : s(u,v) ∈ C) (huC : ∀ t, s(u,t) ∈ C → t = v)
    (hforbid : ∀ e b₁ b₂ w : V, s(u,e) ∈ P → s(u,b₁) ∈ P → s(v,b₂) ∈ P →
      b₁ ≠ e → b₂ ≠ e → b₁ ≠ b₂ →
      ¬ (p u = p w ∧ p w = p b₁) → ¬ (p v = p w ∧ p w = p b₂) → False) :
    6 * C.card + 3 ≤ A.card := by
  obtain ⟨hlower, htight⟩ := role_bound_and_tightness p r A P h hP hA C hC
  obtain ⟨N, hN⟩ := h.2.1
  have hAcard : A.card = 3 * N.card := by
    rw [← hN.2.2, card_biUnion hN.2.1]
    calc
      _ = ∑ _t ∈ N, 3 := sum_congr rfl fun t ht =>
        (tri_counts p (hN.1 t ht).1 (hN.1 t ht).2).2.2.2
      _ = _ := by simp [Nat.mul_comm]
  by_contra! hle
  have hEq : A.card = 6 * C.card := by omega
  have hIntersect := lower_bound_from_roles p r A P h hP hA (C ∩ A)
    (fun x y he hx hy => mem_inter.mpr ⟨hC x y he hx hy, he⟩)
  have hCA := eq_of_subset_of_card_le (inter_subset_left : C ∩ A ⊆ C)
    (show C.card ≤ (C ∩ A).card by omega)
  have huvA : s(u,v) ∈ A := (mem_inter.mp (hCA.symm ▸ huvC)).2
  obtain ⟨D, hD⟩ := h.2.2
  have hT := htight (by omega) D hD
  obtain ⟨e, hue, hve, heD⟩ := triangle_on_edge hD huv (mem_union_left _ huvA)
  have re : r e = 1 :=
    (show ∀ j : Fin 3, positiveCharge 0 0 + positiveCharge 0 j + positiveCharge 0 j = 6 →
      j = 1 by decide) _ (by simpa only [ru, rv] using hT u v e huv hue hve heD)
  have rim_in_source (x y : V) (hx : r x = 0) (hy : r y = 1)
      (he : s(x,y) ∈ A ∪ P) : s(x,y) ∈ P := by
    rcases mem_union.mp he with ha | hp
    · have hr := (hA x y ha).1
      simp [rimPair, hx, hy] at hr
    · exact hp
  have heP := rim_in_source u e ru re (triangle_sides_in_mode hD huv hue hve heD).2.1
  obtain ⟨w, huw, hvw, hwN⟩ := triangle_on_edge hN huv huvA
  obtain ⟨_, huwA, hvwA⟩ := triangle_sides_in_mode hN huv huw hvw hwN
  have rw₂ : r w = 2 := by
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) (r w) with hr | hr | hr
    · exact (hvw (huC w (hC u w huwA ru hr)).symm).elim
    · have hrim := (hA u w huwA).1
      simp [rimPair, ru, hr] at hrim
    · exact hr
  have spoke_ear (x : V) (rx : r x = 0) (hxw : x ≠ w) (hxA : s(x,w) ∈ A) :
      ∃ t, x ≠ t ∧ w ≠ t ∧ ({x,w,t} : Finset V) ∈ D ∧ r t = 1 ∧ s(x,t) ∈ P := by
    obtain ⟨t, hxt, hwt, ht⟩ := triangle_on_edge hD hxw (mem_union_left _ hxA)
    have rt : r t = 1 :=
      (show ∀ j : Fin 3, positiveCharge 0 2 + positiveCharge 0 j + positiveCharge 2 j = 6 →
        j = 1 by decide) _ (by simpa only [rx, rw₂] using hT x w t hxw hxt hwt ht)
    exact ⟨t, hxt, hwt, ht, rt, rim_in_source x t rx rt
      (triangle_sides_in_mode hD hxw hxt hwt ht).2.1⟩
  obtain ⟨b₁, hub₁, hwb₁, hb₁D, rb₁, hb₁P⟩ := spoke_ear u ru huw huwA
  obtain ⟨b₂, hvb₂, hwb₂, hb₂D, rb₂, hb₂P⟩ := spoke_ear v rv hvw hvwA
  have hw_out : w ∉ ({u,v,e} : Finset V) := by
    have hwe : w ≠ e := by intro he; rw [he, re] at rw₂; contradiction
    simp [huw.symm, hvw.symm, hwe]
  have hb₁e : b₁ ≠ e := by
    intro he
    subst b₁
    have hne : ({u,v,e} : Finset V) ≠ ({u,w,e} : Finset V) := by
      intro heq
      have hwmem : w ∈ ({u,w,e} : Finset V) := by simp
      exact hw_out (heq.symm ▸ hwmem)
    have he₁ : s(u,e) ∈ triEdges ({u,v,e} : Finset V) := by
      rw [triEdges_triple _ _ _ huv hue hve]; simp
    exact disjoint_left.mp (hD.2.1 heD hb₁D hne) he₁
      (by rw [triEdges_triple _ _ _ huw hub₁ hwb₁]; simp)
  have hb₂e : b₂ ≠ e := by
    intro he
    subst b₂
    have hne : ({u,v,e} : Finset V) ≠ ({v,w,e} : Finset V) := by
      intro heq
      have hwmem : w ∈ ({v,w,e} : Finset V) := by simp
      exact hw_out (heq.symm ▸ hwmem)
    have he₂ : s(v,e) ∈ triEdges ({u,v,e} : Finset V) := by
      rw [triEdges_triple _ _ _ huv hue hve]; simp
    exact disjoint_left.mp (hD.2.1 heD hb₂D hne) he₂
      (by rw [triEdges_triple _ _ _ hvw hvb₂ hwb₂]; simp)
  have hb₁₂ : b₁ ≠ b₂ := by
    intro hb
    subst b₂
    have hne : ({u,w,b₁} : Finset V) ≠ {v,w,b₁} := by
      intro heq
      have hmem : u ∈ ({v,w,b₁} : Finset V) := heq ▸ (by simp)
      simp [huv, huw, hub₁] at hmem
    have he₁ : s(w,b₁) ∈ triEdges ({u,w,b₁} : Finset V) := by
      rw [triEdges_triple _ _ _ huw hub₁ hwb₁]; simp
    exact disjoint_left.mp (hD.2.1 hb₁D hb₂D hne) he₁
      (by rw [triEdges_triple _ _ _ hvw hvb₂ hwb₂]; simp)
  have mixed (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (ht : ({x,y,z} : Finset V) ∈ D) : ¬ (p x = p y ∧ p y = p z) := by
    have hm := (hD.1 _ ht).2
    rw [map_three p hxy hxz hyz] at hm
    exact (show ∀ i j k : Fin 2, ({i,j,k} : Multiset (Fin 2)) ∈ F0 →
      ¬ (i = j ∧ j = k) by decide) _ _ _ hm
  exact hforbid e b₁ b₂ w heP hb₁P hb₂P hb₁e hb₂e hb₁₂
    (mixed u w b₁ huw hub₁ hwb₁ hb₁D) (mixed v w b₂ hvw hvb₂ hwb₂ hb₂D)

/-- An isolated core edge with two ears prevents equality in the physical size bound. -/
theorem isolated_edge_gap {V : Type*} [DecidableEq V] (p : V → Fin 2)
    (r : V → Fin 3) (P A C : Finset (Sym2 V)) (h : IsAbsorber p P A)
    (hP : ∀ x y, s(x,y) ∈ P → rimPair (r x) (r y) = true)
    (hA : ∀ x y, s(x,y) ∈ A → rimPair (r x) (r y) = false ∧ ¬ (r x = 1 ∧ r y = 1))
    (hC : ∀ x y, s(x,y) ∈ A → r x = 0 → r y = 0 → s(x,y) ∈ C)
    (hsize : P.card = 4 * C.card)
    (u v a b : V) (huv : u ≠ v) (ru : r u = 0) (rv : r v = 0)
    (huvC : s(u,v) ∈ C) (huC : ∀ t, s(u,t) ∈ C → t = v)
    (huP : ∀ t, s(u,t) ∈ P → t = a ∨ t = b)
    (hvP : ∀ t, s(v,t) ∈ P → t = a ∨ t = b) :
    6 * C.card + 3 ≤ A.card := by
  apply leaf_role_gap p r P A C h hP hA hC hsize u v huv ru rv huvC huC
  intro e b₁ b₂ _ heP hb₁P hb₂P hb₁e hb₂e hb₁₂ _ _
  rcases huP e heP with he | he
  · have h₁ := (huP b₁ hb₁P).resolve_left (fun ht => hb₁e (ht.trans he.symm))
    have h₂ := (hvP b₂ hb₂P).resolve_left (fun ht => hb₂e (ht.trans he.symm))
    exact hb₁₂ (h₁.trans h₂.symm)
  · have h₁ := (huP b₁ hb₁P).resolve_right (fun ht => hb₁e (ht.trans he.symm))
    have h₂ := (hvP b₂ hb₂P).resolve_right (fun ht => hb₂e (ht.trans he.symm))
    exact hb₁₂ (h₁.trans h₂.symm)

/-- A leaf can obstruct equality even in a connected core. Its two ears
have its label and the other ears at its neighbour have the opposite label. -/
theorem labelled_leaf_gap {V : Type*} [DecidableEq V] (p : V → Fin 2)
    (r : V → Fin 3) (P A C : Finset (Sym2 V)) (h : IsAbsorber p P A)
    (hP : ∀ x y, s(x,y) ∈ P → rimPair (r x) (r y) = true)
    (hA : ∀ x y, s(x,y) ∈ A → rimPair (r x) (r y) = false ∧ ¬ (r x = 1 ∧ r y = 1))
    (hC : ∀ x y, s(x,y) ∈ A → r x = 0 → r y = 0 → s(x,y) ∈ C)
    (hsize : P.card = 4 * C.card)
    (u v a b : V) (huv : u ≠ v) (ru : r u = 0) (rv : r v = 0)
    (huvC : s(u,v) ∈ C) (huC : ∀ t, s(u,t) ∈ C → t = v)
    (huP : ∀ t, s(u,t) ∈ P → (t = a ∨ t = b) ∧ p t = p u)
    (hvP : ∀ t, s(v,t) ∈ P → t = a ∨ t = b ∨ p t = p v)
    (hpne : p u ≠ p v) :
    6 * C.card + 3 ≤ A.card := by
  apply leaf_role_gap p r P A C h hP hA hC hsize u v huv ru rv huvC huC
  intro e b₁ b₂ w heP hb₁P hb₂P hb₁e hb₂e hb₁₂ hm₁ hm₂
  have hvb₂ : p b₂ = p v := by
    rcases hvP b₂ hb₂P with h₂ | h₂ | h₂
    · rcases (huP e heP).1 with he | he
      · exact (hb₂e (h₂.trans he.symm)).elim
      · have h₁ := (huP b₁ hb₁P).1.resolve_right (fun ht => hb₁e (ht.trans he.symm))
        exact (hb₁₂ (h₁.trans h₂.symm)).elim
    · rcases (huP e heP).1 with he | he
      · have h₁ := (huP b₁ hb₁P).1.resolve_left (fun ht => hb₁e (ht.trans he.symm))
        exact (hb₁₂ (h₁.trans h₂.symm)).elim
      · exact (hb₂e (h₂.trans he.symm)).elim
    · exact h₂
  rw [(huP b₁ hb₁P).2] at hm₁
  rw [hvb₂] at hm₂
  exact (show ∀ i j k : Fin 2, i ≠ j → ¬ (i = k ∧ k = i) →
    ¬ (j = k ∧ k = j) → False by decide) _ _ _ hpne hm₁ hm₂

#print axioms core_triangle_free
#print axioms minimum_path_absorber
#print axioms assemble_path_blocks
#print axioms isolated_edge_gap
#print axioms labelled_leaf_gap

end PartitionedTriangleAbsorption.SignedCertificate.TriangleFreeCore
