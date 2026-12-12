import OMAReductions.R_mo_106746_R1

namespace JohnsonGenusDartCount

open OMA.S_mo_106746 Finset SimpleGraph

abbrev johnsonDecidableRel (n k : ℕ) : DecidableRel (johnson n k).Adj := fun s t =>
  inferInstanceAs (Decidable (s ≠ t ∧ (s.val ∩ t.val).card + 1 = k))

theorem vertex_card (n k : ℕ) : Nat.card (Vertex n k) = n.choose k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype ((univ : Finset (Fin n)).powersetCard k)
    (fun s => by simp), card_powersetCard, card_univ, Fintype.card_fin]

private def exchange {n k : ℕ} (s : Vertex n k) (p : s.val × ↥s.valᶜ) :
    (johnson n k).neighborSet s := by
  let t := insert p.2.val (s.val.erase p.1.val)
  have hnew : p.2.val ∉ s.val := mem_compl.mp p.2.property
  have ht : t.card = k := by
    have h := card_erase_add_one p.1.property
    rw [card_insert_of_notMem (fun hn => hnew (mem_of_mem_erase hn))]
    simpa [s.property] using h
  refine ⟨⟨t, ht⟩, ?_⟩
  change s ≠ (⟨t, ht⟩ : Vertex n k) ∧ (s.val ∩ t).card + 1 = k
  constructor
  · intro h
    have hst : s.val = t := congrArg Subtype.val h
    exact hnew (Eq.mpr (congrArg (fun u => p.2.val ∈ u) hst) (mem_insert_self _ _))
  · have hst : s.val ∩ t = s.val.erase p.1.val := by
      ext x
      simp only [mem_inter, t, mem_insert, mem_erase]
      grind
    rw [hst, card_erase_add_one p.1.property, s.property]

private theorem delete_add_sdiff_left {n k : ℕ} (s : Vertex n k) (p : s.val × ↥s.valᶜ) :
    s.val \ (exchange s p).val.val = {p.1.val} := by
  have hnew : p.2.val ∉ s.val := mem_compl.mp p.2.property
  have hin := p.1.property
  ext x
  change x ∈ s.val \ insert p.2.val (s.val.erase p.1.val) ↔ x ∈ ({p.1.val} : Finset (Fin n))
  simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
  grind

private theorem delete_add_sdiff_right {n k : ℕ} (s : Vertex n k) (p : s.val × ↥s.valᶜ) :
    (exchange s p).val.val \ s.val = {p.2.val} := by
  have hnew : p.2.val ∉ s.val := mem_compl.mp p.2.property
  ext x
  change x ∈ insert p.2.val (s.val.erase p.1.val) \ s.val ↔ x ∈ ({p.2.val} : Finset (Fin n))
  simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
  grind

private theorem exchange_injective {n k : ℕ} (s : Vertex n k) :
    Function.Injective (exchange s) := by
  intro p q h
  have h₁ := delete_add_sdiff_left s p
  have h₂ := delete_add_sdiff_right s p
  rw [h, delete_add_sdiff_left] at h₁
  rw [h, delete_add_sdiff_right] at h₂
  exact Prod.ext (Subtype.ext (singleton_inj.mp h₁.symm))
    (Subtype.ext (singleton_inj.mp h₂.symm))

private theorem exchange_surjective {n k : ℕ} (s : Vertex n k) :
    Function.Surjective (exchange s) := by
  intro t
  have ht := t.val.property
  have hs := s.property
  have hi : (s.val ∩ t.val.val).card + 1 = k := t.property.2
  have hd₁ := card_sdiff_add_card_inter s.val t.val.val
  have hd₂ := card_sdiff_add_card_inter t.val.val s.val
  rw [inter_comm t.val.val s.val] at hd₂
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (s.val \ t.val.val).card = 1 by omega)
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (t.val.val \ s.val).card = 1 by omega)
  have hsa : a ∈ s.val ∧ a ∉ t.val.val := mem_sdiff.mp (by rw [ha]; exact mem_singleton_self _)
  have htb : b ∈ t.val.val ∧ b ∉ s.val := mem_sdiff.mp (by rw [hb]; exact mem_singleton_self _)
  refine ⟨(⟨a, hsa.1⟩, ⟨b, mem_compl.mpr htb.2⟩), Subtype.ext (Subtype.ext ?_)⟩
  change insert b (s.val.erase a) = t.val.val
  ext x
  simp only [mem_insert, mem_erase]
  have h₁ : x ∈ s.val ∧ x ∉ t.val.val ↔ x = a := by rw [← mem_sdiff, ha, mem_singleton]
  have h₂ : x ∈ t.val.val ∧ x ∉ s.val ↔ x = b := by rw [← mem_sdiff, hb, mem_singleton]
  grind

/-- A neighbor is specified by its deleted element and its inserted element. -/
theorem neighbor_card (n k : ℕ) (s : Vertex n k) :
    Nat.card ((johnson n k).neighborSet s) = k * (n - k) := by
  let e := Equiv.ofBijective (exchange s) ⟨exchange_injective s, exchange_surjective s⟩
  rw [← Nat.card_congr e, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Fintype.card_coe, s.property]

theorem dart_card (n k : ℕ) : Nat.card (johnson n k).Dart = n.choose k * (k * (n - k)) := by
  let _ := johnsonDecidableRel n k
  rw [Nat.card_eq_fintype_card, dart_card_eq_sum_degrees]
  have h (s : Vertex n k) : (johnson n k).degree s = k * (n - k) := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, neighbor_card]
  simp only [h, sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, vertex_card]

end JohnsonGenusDartCount

namespace JohnsonGenusEuler

open OMA.S_mo_106746 Equiv Equiv.Perm Finset

/-! The sign argument for Euler parity is adapted from @L-sky's path-complement
reduction `oeis-a393289.R1` in Left to Solve PR #193078. Here the rotation and
face permutations act directly on `SimpleGraph.Dart`. -/

private abbrev Orbit {α : Type*} (p : Perm α) := Quotient (SameCycle.setoid p)

private theorem orbit_card_eq {α β : Type*} (p : Perm α) (label : α → β)
    (hlabel : ∀ x y, p.SameCycle x y ↔ label x = label y) (hs : Function.Surjective label) :
    Nat.card (Orbit p) = Nat.card β := by
  let lift : Orbit p → β := Quotient.lift label (fun a b h => (hlabel a b).mp h)
  have hbi : Function.Bijective lift := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b => exact fun h => Quotient.sound ((hlabel a b).mpr h)
    · intro b
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨Quotient.mk _ a, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective lift hbi)

private theorem sign_orbits {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) (hf : ∀ x, f x ≠ x) :
    sign f = (-1) ^ (Fintype.card α + Nat.card (Orbit f)) := by
  have hsupp (x : α) : x ∈ f.support := mem_support.2 (hf x)
  have hmem (x : α) : f.cycleOf x ∈ f.cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.2 (hsupp x)
  have hcount : Nat.card (Orbit f) = Nat.card ↥f.cycleFactorsFinset := by
    apply orbit_card_eq f (fun x => ⟨f.cycleOf x, hmem x⟩)
    · intro x y
      constructor
      · exact fun h => Subtype.ext h.cycleOf_eq
      · intro h
        have heq : f.cycleOf x = f.cycleOf y := congrArg Subtype.val h
        have hy : y ∈ (f.cycleOf x).support := by
          rw [heq, mem_support_cycleOf_iff]
          exact ⟨SameCycle.refl _ _, hsupp y⟩
        exact (mem_support_cycleOf_iff.1 hy).1
    · rintro ⟨c, hc⟩
      obtain ⟨x, hx, -⟩ := (mem_cycleFactorsFinset_iff.1 hc).1
      exact ⟨x, Subtype.ext (cycle_is_cycleOf (mem_support.2 hx) hc).symm⟩
  have huniv : f.support = Finset.univ := by ext x; simp [hf x]
  rw [sign_of_cycleType, sum_cycleType, huniv, Finset.card_univ, hcount,
    Nat.card_eq_fintype_card, Fintype.card_coe, cycleType_def, Multiset.card_map]
  rfl

section Rotation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem rot_tail {r : Perm G.Dart} (hr : isRotation G r) (d : G.Dart) : (r d).fst = d.fst :=
  (hr _ _).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))

private abbrev face (r : Perm G.Dart) := r * reverseDart G

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem face_tail {r : Perm G.Dart} (hr : isRotation G r) (d : G.Dart) :
    (face G r d).fst = d.snd := rot_tail G hr d.symm

omit [DecidableEq V] in
private theorem has_dart (hdegree : ∀ v, 2 ≤ G.degree v) :
    Function.Surjective (fun d : G.Dart => d.fst) := by
  intro v
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card from by
    rw [G.card_neighborFinset_eq_degree]
    exact zero_lt_two.trans_le (hdegree v))
  exact ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, rfl⟩

omit [DecidableEq V] in
private theorem rotation_moves (hdegree : ∀ v, 2 ≤ G.degree v) {r : Perm G.Dart}
    (hr : isRotation G r) (d : G.Dart) : r d ≠ d := by
  intro h
  have hgt : 1 < (G.neighborFinset d.fst).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact one_lt_two.trans_le (hdegree d.fst)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  let a : G.Dart := ⟨(d.fst, u), (G.mem_neighborFinset _ _).1 hu⟩
  let b : G.Dart := ⟨(d.fst, v), (G.mem_neighborFinset _ _).1 hv⟩
  have h₁ := ((hr d a).mpr rfl).eq_of_left h
  have h₂ := ((hr d b).mpr rfl).eq_of_left h
  exact huv (congrArg (fun e : G.Dart => e.snd) (h₁.symm.trans h₂))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem face_moves {r : Perm G.Dart} (hr : isRotation G r) (d : G.Dart) :
    face G r d ≠ d := by
  intro h
  have he := face_tail G hr d
  rw [h] at he
  exact d.fst_ne_snd he

omit [DecidableEq V] in
private theorem face_sq_moves (hdegree : ∀ v, 2 ≤ G.degree v) {r : Perm G.Dart}
    (hr : isRotation G r) (d : G.Dart) : face G r (face G r d) ≠ d := by
  intro h
  have h₁ := face_tail G hr d
  have h₂ := face_tail G hr (face G r d)
  rw [h] at h₂
  have hs : face G r d = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h₁ h₂.symm)
  exact rotation_moves G hdegree hr d.symm hs

theorem face_bound (hdegree : ∀ v, 2 ≤ G.degree v) {r : Perm G.Dart}
    (hr : isRotation G r) : 3 * faces G r ≤ Nat.card G.Dart := by
  classical
  let f := face G r
  let _ := Fintype.ofFinite (Orbit f)
  let label : G.Dart → Orbit f := Quotient.mk _
  have hstep (d : G.Dart) : label (f d) = label d :=
    Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))
  have lower (c : Orbit f) : 3 ≤ (Finset.univ.filter fun d => label d = c).card := by
    induction c using Quotient.inductionOn with
    | _ d =>
      change 3 ≤ (Finset.univ.filter fun e => label e = label d).card
      have hsub : ({f (f d), f d, d} : Finset G.Dart) ⊆ Finset.univ.filter fun e => label e = label d := by
        simp [Finset.insert_subset_iff, hstep]
      have h₁ : f d ≠ d := face_moves G hr d
      have h₂ : f (f d) ≠ d := face_sq_moves G hdegree hr d
      have h₃ : f (f d) ≠ f d := fun h => h₁ (f.injective h)
      simpa [Finset.card_insert_of_notMem, h₁, h₂, h₃] using Finset.card_le_card hsub
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Orbit f))) (fun c _ => lower c)
  have ht := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ label
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at ht
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ht] at h
  change 3 * Nat.card (Orbit f) ≤ Nat.card G.Dart
  simpa only [Nat.card_eq_fintype_card, Nat.mul_comm 3] using h

theorem rotation_parity (hdegree : ∀ v, 2 ≤ G.degree v) {r : Perm G.Dart}
    (hr : isRotation G r) : ∃ e, Nat.card G.Dart = 2 * e ∧ Even (faces G r + Nat.card V + e) := by
  classical
  let rev := reverseDart G
  have hrev₂ : rev ^ 2 = 1 := by
    apply Equiv.ext
    intro d
    exact d.symm_symm
  have hrev_ne (d : G.Dart) : rev d ≠ d := by
    intro h
    exact d.snd_ne_fst (congrArg (fun d : G.Dart => d.fst) h)
  have hno : IsEmpty (Function.fixedPoints rev) := ⟨fun d => hrev_ne d.val d.property⟩
  have hrev := sign_of_pow_two_eq_one (σ := rev) hrev₂
  simp only [Fintype.card_of_isEmpty, Nat.sub_zero] at hrev
  let e := G.edgeFinset.card
  have hc : Fintype.card G.Dart = 2 * e := G.dart_card_eq_twice_card_edges
  rw [hc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hrev
  have htail : Nat.card (Orbit r) = Nat.card V := orbit_card_eq r (fun d => d.fst) hr (has_dart G hdegree)
  have hR := sign_orbits r (rotation_moves G hdegree hr)
  have hF := sign_orbits (face G r) (face_moves G hr)
  rw [htail] at hR
  change sign (r * rev) = (-1) ^ (Fintype.card G.Dart + faces G r) at hF
  rw [Equiv.Perm.sign_mul, hR, hrev, hc, pow_add, pow_add, pow_mul] at hF
  have hsign : (-1 : ℤˣ) ^ (Nat.card V + e) = (-1) ^ faces G r := by
    rw [pow_add]
    simpa using hF
  refine ⟨e, by simpa only [Nat.card_eq_fintype_card] using hc, ?_⟩
  apply (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp
  rw [add_assoc, pow_add, ← hsign, ← pow_add, ← two_mul, pow_mul]
  simp

theorem rotation_exists (hdegree : ∀ v, 2 ≤ G.degree v) : ∃ r : Perm G.Dart, isRotation G r := by
  classical
  let order (v : V) := (G.neighborFinset v).toList.formPerm
  have hs (v : V) : (order v).support = G.neighborFinset v := by
    have hlen : 2 ≤ (G.neighborFinset v).toList.length := by
      rw [Finset.length_toList, G.card_neighborFinset_eq_degree]
      exact hdegree v
    rw [List.support_formPerm_of_nodup _ (G.neighborFinset v).nodup_toList, Finset.toList_toFinset]
    intro x h
    rw [h] at hlen
    simp at hlen
  have hc (v : V) : (order v).IsCycle := by
    apply List.isCycle_formPerm (G.neighborFinset v).nodup_toList
    rw [Finset.length_toList, G.card_neighborFinset_eq_degree]
    exact hdegree v
  have hm (v w : V) (hw : G.Adj v w) : w ∈ (order v).support := by
    rw [hs]
    exact (G.mem_neighborFinset v w).mpr hw
  have hin (v w : V) (hw : G.Adj v w) : G.Adj v (order v w) := by
    apply (G.mem_neighborFinset v _).mp
    rw [← hs]
    exact apply_mem_support.mpr (hm v w hw)
  have hinv (v w : V) (hw : G.Adj v w) : G.Adj v ((order v)⁻¹ w) := by
    apply (G.mem_neighborFinset v _).mp
    rw [← hs, ← support_inv]
    exact apply_mem_support.mpr (by simpa only [support_inv] using hm v w hw)
  let r : Perm G.Dart := {
    toFun := fun d => ⟨(d.fst, order d.fst d.snd), hin d.fst d.snd d.adj⟩
    invFun := fun d => ⟨(d.fst, (order d.fst)⁻¹ d.snd), hinv d.fst d.snd d.adj⟩
    left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by simp))
    right_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by simp)) }
  have hr (d : G.Dart) (j : ℕ) : ((r ^ j) d).toProd = (d.fst, (order d.fst ^ j) d.snd) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      change (((r ^ j) d).fst, order ((r ^ j) d).fst ((r ^ j) d).snd) = _
      have hf := congrArg (fun p : V × V => p.1) ih
      have hs := congrArg (fun p : V × V => p.2) ih
      exact Prod.ext hf (by rw [show ((r ^ j) d).fst = d.fst from hf,
        show ((r ^ j) d).snd = (order d.fst ^ j) d.snd from hs])
  refine ⟨r, ?_⟩
  intro d q
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
    exact (congrArg Prod.fst (hr d j)).symm
  · intro he
    have h₁ := mem_support.mp (hm d.fst d.snd d.adj)
    have h₂ := mem_support.mp (hm q.fst q.snd q.adj)
    rw [← he] at h₂
    obtain ⟨j, hj⟩ := ((hc d.fst).sameCycle h₁ h₂).exists_nat_pow_eq
    refine ⟨j, ?_⟩
    rw [zpow_natCast]
    apply SimpleGraph.Dart.ext
    rw [hr, hj, he]

theorem euler_bound (hdegree : ∀ v, 2 ≤ G.degree v)
    (hnumeric : 6 * Nat.card V ≤ Nat.card G.Dart + 12) (hDpos : Nat.card G.Dart ≠ 0) :
    12 + Nat.card G.Dart ≤ 12 * orientableGenus G + 6 * Nat.card V := by
  obtain ⟨r, hr⟩ := rotation_exists G hdegree
  obtain ⟨e, hD, hparity⟩ := rotation_parity G hdegree hr
  let S : Set ℕ := {g | ∃ r : Perm G.Dart, isRotation G r ∧
    2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r}
  have hnonempty : S.Nonempty := by
    have hF := face_bound G hdegree hr
    refine ⟨(2 + e - (Nat.card V + faces G r)) / 2, r, hr, ?_⟩
    rw [hD] at hnumeric hF ⊢
    obtain ⟨z, hz⟩ := hparity
    omega
  unfold orientableGenus
  rw [if_neg hDpos]
  change 12 + Nat.card G.Dart ≤ 12 * sInf S + 6 * Nat.card V
  obtain ⟨rot, hrot, hEuler⟩ := Nat.sInf_mem hnonempty
  have hF := face_bound G hdegree hrot
  omega

theorem realizes_rotation (hdegree : ∀ v, 2 ≤ G.degree v)
    (hnumeric : 6 * Nat.card V ≤ Nat.card G.Dart + 12) {r : Perm G.Dart} (hr : isRotation G r) :
    ∃ g : ℕ, 2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r := by
  obtain ⟨e, hD, hparity⟩ := rotation_parity G hdegree hr
  have hF := face_bound G hdegree hr
  refine ⟨(2 + e - (Nat.card V + faces G r)) / 2, ?_⟩
  rw [hD] at hnumeric hF ⊢
  obtain ⟨z, hz⟩ := hparity
  omega

theorem rotation_at_genus (hdegree : ∀ v, 2 ≤ G.degree v)
    (hnumeric : 6 * Nat.card V ≤ Nat.card G.Dart + 12) (hDpos : Nat.card G.Dart ≠ 0) :
    ∃ r : Perm G.Dart, isRotation G r ∧
      2 + Nat.card G.Dart / 2 = 2*orientableGenus G + Nat.card V + faces G r := by
  obtain ⟨r, hr⟩ := rotation_exists G hdegree
  obtain ⟨g, hg⟩ := realizes_rotation G hdegree hnumeric hr
  unfold orientableGenus
  rw [if_neg hDpos]
  have hs : {g : ℕ | ∃ r : Perm G.Dart, isRotation G r ∧
    2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r}.Nonempty := ⟨g, r, hr, hg⟩
  exact Nat.sInf_mem hs

end Rotation

private theorem sum_le_prod_add_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a + b ≤ a * b + 1 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  nlinarith [Nat.zero_le (x * y)]

theorem johnson_numeric (n k : ℕ) (h : 2 ≤ k * (n - k)) :
    6 * n.choose k ≤ n.choose k * (k * (n - k)) + 12 := by
  by_cases hb : 6 ≤ k * (n - k)
  · rw [Nat.mul_comm 6]
    exact (Nat.mul_le_mul_left (n.choose k) hb).trans (Nat.le_add_right _ _)
  · have ha : 0 < k := by by_contra! h'; simp [Nat.eq_zero_of_le_zero h'] at h
    have hc : 0 < n - k := by
      by_contra! h'
      simp [Nat.eq_zero_of_le_zero h'] at h
    have hu := sum_le_prod_add_one ha hc
    have hn : n < 7 := by omega
    have hk : k < 7 := by omega
    have small : ∀ i j : Fin 7, 2 ≤ j.val * (i.val - j.val) →
        6 * i.val.choose j.val ≤ i.val.choose j.val * (j.val * (i.val - j.val)) + 12 := by
      decide +kernel
    exact small ⟨n, hn⟩ ⟨k, hk⟩ h

theorem johnson_bound (n k : ℕ) (h : 2 ≤ k * (n - k)) :
    12 + Nat.card (johnson n k).Dart ≤ 12 * genus n k + 6 * n.choose k := by
  let _ : DecidableRel (johnson n k).Adj := JohnsonGenusDartCount.johnsonDecidableRel n k
  rw [← JohnsonGenusDartCount.vertex_card n k]
  apply euler_bound (johnson n k)
  · intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      JohnsonGenusDartCount.neighbor_card]
    exact h
  · rw [JohnsonGenusDartCount.vertex_card, JohnsonGenusDartCount.dart_card]
    exact johnson_numeric n k h
  · rw [JohnsonGenusDartCount.dart_card]
    have hk : k ≤ n := by by_contra! h'; simp [Nat.sub_eq_zero_of_le h'.le] at h
    exact (Nat.mul_pos (Nat.choose_pos hk) (zero_lt_two.trans_le h)).ne'


end JohnsonGenusEuler

namespace JohnsonGenusTransport

open OMA.S_mo_106746 Equiv Equiv.Perm Finset

theorem sameCycle_congr {α β : Type*} (e : α ≃ β) (p : Perm α) (a b : α) :
    p.SameCycle a b ↔ (e.permCongrHom p).SameCycle (e a) (e b) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← map_zpow]
    simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply, hi]
  · rintro ⟨i, hi⟩
    refine ⟨i, e.injective ?_⟩
    rw [← map_zpow] at hi
    simpa only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply] using hi

section Graph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph isomorphism transports the two ordered endpoints of every dart. -/
def dartEquiv (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.mpr d.adj⟩
  left_inv d := by apply SimpleGraph.Dart.ext; simp
  right_inv d := by apply SimpleGraph.Dart.ext; simp

@[simp] theorem dartEquiv_fst (e : G ≃g H) (d : G.Dart) :
    (dartEquiv e d).fst = e d.fst := rfl

@[simp] theorem dartEquiv_reverse (e : G ≃g H) (d : G.Dart) :
    dartEquiv e (reverseDart G d) = reverseDart H (dartEquiv e d) :=
  SimpleGraph.Dart.ext _ _ rfl

private theorem reverse_congr (e : G ≃g H) :
    (dartEquiv e).permCongrHom (reverseDart G) = reverseDart H := by
  ext1 d
  obtain ⟨a, rfl⟩ := (dartEquiv e).surjective d
  simpa only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply] using
    dartEquiv_reverse e a

theorem rotation_congr (e : G ≃g H) {r : Perm G.Dart} (hr : isRotation G r) :
    isRotation H ((dartEquiv e).permCongrHom r) := by
  intro d f
  obtain ⟨a, rfl⟩ := (dartEquiv e).surjective d
  obtain ⟨b, rfl⟩ := (dartEquiv e).surjective f
  rw [← sameCycle_congr (dartEquiv e) r, hr a b, dartEquiv_fst, dartEquiv_fst]
  exact e.injective.eq_iff.symm

theorem faces_congr (e : G ≃g H) (r : Perm G.Dart) :
    faces G r = faces H ((dartEquiv e).permCongrHom r) := by
  unfold faces
  apply Nat.card_congr (Quotient.congr (dartEquiv e) ?_)
  intro a b
  change (r * reverseDart G).SameCycle a b ↔
    ((dartEquiv e).permCongrHom r * reverseDart H).SameCycle (dartEquiv e a) (dartEquiv e b)
  have hs := sameCycle_congr (dartEquiv e) (r * reverseDart G) a b
  rwa [map_mul, reverse_congr] at hs

private def realizable (J : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ r : Perm J.Dart, isRotation J r ∧
    2 + Nat.card J.Dart / 2 = 2 * g + Nat.card V + faces J r

private theorem realizable_of_iso (e : G ≃g H) {g : ℕ} (h : realizable G g) : realizable H g := by
  obtain ⟨r, hr, he⟩ := h
  refine ⟨_, rotation_congr e hr, ?_⟩
  simpa only [← Nat.card_congr (dartEquiv e), ← Nat.card_congr e.toEquiv, ← faces_congr e r] using he

/-- Orientable genus is unchanged by relabeling the underlying graph. -/
theorem genus_iso (e : G ≃g H) : orientableGenus G = orientableGenus H := by
  have hsets : {g : ℕ | realizable G g} = {g : ℕ | realizable H g} := by
    ext g
    exact ⟨realizable_of_iso e, realizable_of_iso e.symm⟩
  change (if Nat.card G.Dart = 0 then 0 else sInf {g | realizable G g}) =
    (if Nat.card H.Dart = 0 then 0 else sInf {g | realizable H g})
  rw [hsets, Nat.card_congr (dartEquiv e)]

end Graph

private def complementVertex {n k : ℕ} (hk : k ≤ n) : Vertex n k ≃ Vertex n (n - k) where
  toFun s := ⟨s.valᶜ, by simp [Finset.card_compl, s.property]⟩
  invFun s := ⟨s.valᶜ, by simp [Finset.card_compl, s.property, Nat.sub_sub_self hk]⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv s := Subtype.ext (compl_compl s.val)

/-- Taking complements exchanges the Johnson graphs at ranks `k` and `n-k`. -/
def johnson_complement {n k : ℕ} (hk : k ≤ n) : johnson n k ≃g johnson n (n - k) where
  toEquiv := complementVertex hk
  map_rel_iff' := by
    intro s t
    change (_ ≠ _ ∧ (s.valᶜ ∩ t.valᶜ).card + 1 = n - k) ↔
      (s ≠ t ∧ (s.val ∩ t.val).card + 1 = k)
    have hn : (s.valᶜ ∩ t.valᶜ).card = n - (s.val ∪ t.val).card := by
      rw [← Finset.compl_union, Finset.card_compl, Fintype.card_fin]
    have hsum := Finset.card_union_add_card_inter s.val t.val
    rw [s.property, t.property] at hsum
    have hbound : (s.val ∪ t.val).card ≤ n := by
      simpa only [Fintype.card_fin] using (Finset.card_le_univ (s.val ∪ t.val))
    rw [hn]
    constructor
    · rintro ⟨hne, harr⟩
      exact ⟨fun hst => hne (congrArg (complementVertex hk) hst), by omega⟩
    · rintro ⟨hne, harr⟩
      exact ⟨fun hst => hne ((complementVertex hk).injective hst), by omega⟩

end JohnsonGenusTransport

namespace JohnsonGenusOrbitSplicing

open Equiv Equiv.Perm

abbrev Orbits {α : Type*} (p : Perm α) := Quotient (SameCycle.setoid p)

def orbit {α : Type*} (p : Perm α) (a : α) : Orbits p := Quotient.mk _ a

private theorem orbit_step {α : Type*} (p : Perm α) (a : α) : orbit p (p a) = orbit p a :=
  Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))

private theorem label_constant {α β : Type*} [Finite α] (p : Perm α) (f : α → β)
    (hf : ∀ x, f (p x) = f x) {x y : α} (h : p.SameCycle x y) : f x = f y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ← ih]

theorem orbit_card_of_labels {α β : Type*} (p : Perm α) (f : α → β)
    (hf : ∀ x y, p.SameCycle x y ↔ f x = f y) (hs : Function.Surjective f) :
    Nat.card (Orbits p) = Nat.card β := by
  let q : Orbits p → β := Quotient.lift f (fun _ _ h => (hf _ _).mp h)
  have hq : Function.Bijective q := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y => exact fun h => Quotient.sound ((hf x y).mpr h)
    · intro b
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨orbit p a, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective q hq)

@[simp] theorem conjugated_cycle {α β : Type*} (e : α ≃ β) (p : Perm α) (x y : α) :
    (e.permCongrHom p).SameCycle (e x) (e y) ↔ p.SameCycle x y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, e.injective ?_⟩
    rwa [← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply, symm_apply_apply] at hz
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply, symm_apply_apply, hz]

theorem orbit_card_congr {α β : Type*} (e : α ≃ β) (p : Perm α) :
    Nat.card (Orbits (e.permCongrHom p)) = Nat.card (Orbits p) := by
  symm
  exact Nat.card_congr (Quotient.congr e (fun x y => (conjugated_cycle e p x y).symm))

theorem sigma_orbit_card {α : Type*} [Fintype α] {U : α → Type*} [∀ a, Finite (U a)]
    (p : ∀ a, Perm (U a)) :
    Nat.card (Orbits (Equiv.Perm.sigmaCongrRightHom U p)) = ∑ a, Nat.card (Orbits (p a)) := by
  let q := Equiv.Perm.sigmaCongrRightHom U p
  let f (x : Sigma U) : Σ a, Orbits (p a) := ⟨x.1, orbit (p x.1) x.2⟩
  rw [← Nat.card_sigma]
  apply orbit_card_of_labels q f
  · rintro ⟨a, x⟩ ⟨b, y⟩
    constructor
    · rintro ⟨z, hz⟩
      rw [show q = Equiv.Perm.sigmaCongrRightHom U p from rfl, ← map_zpow] at hz
      change (⟨a, (p a ^ z) x⟩ : Sigma U) = ⟨b, y⟩ at hz
      rw [← hz]
      exact congrArg (Sigma.mk a) (Quotient.sound ⟨z, rfl⟩)
    · intro h
      have hab : a = b := congrArg Sigma.fst h
      subst b
      have he : orbit (p a) x = orbit (p a) y := eq_of_heq (Sigma.mk.inj h).2
      obtain ⟨z, hz⟩ := Quotient.exact he
      refine ⟨z, ?_⟩
      rw [show q = Equiv.Perm.sigmaCongrRightHom U p from rfl, ← map_zpow]
      change (⟨a, (p a ^ z) x⟩ : Sigma U) = ⟨a, y⟩
      rw [hz]
  · rintro ⟨a, c⟩
    induction c using Quotient.inductionOn with
    | _ c => exact ⟨⟨a, c⟩, rfl⟩

section Collapse

variable {β : Type*} [DecidableEq β]

private def collapse (a b x : β) : β := if x = b then a else x

private theorem collapse_eq {a b x y : β} (h : collapse a b x = collapse a b y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold collapse at h
  split at h <;> split at h <;> grind

private theorem collapse_range_lower [Finite β] (a b : β) :
    Nat.card β ≤ Nat.card (Set.range (collapse a b)) + 1 := by
  let f (x : β) : Option (Set.range (collapse a b)) :=
    if x = b then none else some ⟨collapse a b x, ⟨x, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    unfold f at h
    split at h <;> split at h <;> simp_all [collapse]
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite (Set.range (collapse a b))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using Nat.card_le_card_of_injective f hf

private theorem collapse_range_exact [Finite β] {a b : β} (hab : a ≠ b) :
    Nat.card (Set.range (collapse a b)) + 1 = Nat.card β := by
  let f (x : Option (Set.range (collapse a b))) : β := x.elim b Subtype.val
  have hne (x : Set.range (collapse a b)) : x.val ≠ b := by
    obtain ⟨v, hv⟩ := x.property
    rw [← hv]
    by_cases h : v = b <;> simp [collapse, h, hab]
  have hi : Function.Injective f := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact (hne y h.symm).elim
    · exact (hne x h).elim
    · exact congrArg some (Subtype.ext h)
  have hs : Function.Surjective f := by
    intro x
    by_cases h : x = b
    · exact ⟨none, h.symm⟩
    · exact ⟨some ⟨x, ⟨x, by simp [collapse, h]⟩⟩, rfl⟩
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite (Set.range (collapse a b))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
    Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)

end Collapse

section Splice

variable {α : Type*} [DecidableEq α] [Finite α]

private noncomputable def swapLabel (p : Perm α) (a b x : α) : Orbits p := by
  classical exact collapse (orbit p a) (orbit p b) (orbit p x)

omit [Finite α] in
private theorem swapLabel_step (p : Perm α) (a b x : α) :
    swapLabel p a b ((swap a b * p) x) = swapLabel p a b x := by
  classical
  rw [Equiv.Perm.mul_apply]
  unfold swapLabel
  by_cases ha : p x = a
  · rw [ha, swap_apply_left, ← orbit_step p x, ha]
    by_cases h : orbit p a = orbit p b <;> simp [collapse, h]
  · by_cases hb : p x = b
    · rw [hb, swap_apply_right, ← orbit_step p x, hb]
      by_cases h : orbit p a = orbit p b <;> simp [collapse, h]
    · rw [swap_apply_of_ne_of_ne ha hb, orbit_step]

private noncomputable def swapOrbitMap (p : Perm α) (a b : α) :
    Orbits (swap a b * p) → Set.range (swapLabel p a b) :=
  Quotient.lift (fun x => ⟨swapLabel p a b x, ⟨x, rfl⟩⟩)
    (fun _ _ h => Subtype.ext (label_constant _ _ (swapLabel_step p a b) h))

private theorem swapOrbitMap_surjective (p : Perm α) (a b : α) :
    Function.Surjective (swapOrbitMap p a b) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨orbit (swap a b * p) x, rfl⟩

omit [DecidableEq α] [Finite α] in
private theorem range_swapLabel (p : Perm α) (a b : α) :
    Set.range (swapLabel p a b) = Set.range (by classical exact collapse (orbit p a) (orbit p b)) := by
  classical
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨orbit p y, rfl⟩
  · rintro ⟨y, rfl⟩
    induction y using Quotient.inductionOn with
    | _ y => exact ⟨y, rfl⟩

/-- One splice changes the orbit count of the face permutation by at most one. -/
theorem orbit_card_le_swap_add_one (p : Perm α) (a b : α) :
    Nat.card (Orbits p) ≤ Nat.card (Orbits (swap a b * p)) + 1 := by
  classical
  have h := Nat.card_le_card_of_surjective _ (swapOrbitMap_surjective p a b)
  exact (collapse_range_lower (orbit p a) (orbit p b)).trans (by rw [← range_swapLabel]; omega)

private theorem sameCycle_after_splice (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    (swap a b * p).SameCycle a b := by
  let q := swap a b * p
  have hex : ∃ n : ℕ, 0 < n ∧ (p ^ n) a = a := by
    refine ⟨orderOf p, (isOfFinOrder_of_finite p).orderOf_pos, ?_⟩
    simp [pow_orderOf_eq_one]
  let n := Nat.find hex
  have hn : 0 < n ∧ (p ^ n) a = a := Nat.find_spec hex
  have hbefore (k : ℕ) (hk : k < n) : (q ^ k) a = (p ^ k) a := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k < n := by omega
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih hlt]
      change swap a b (p ((p ^ k) a)) = p ((p ^ k) a)
      apply swap_apply_of_ne_of_ne
      · intro h
        have he : (p ^ (k + 1)) a = a := by rwa [pow_succ', Equiv.Perm.mul_apply]
        exact (Nat.find_min' hex ⟨Nat.succ_pos k, he⟩).not_gt hk
      · intro h
        apply hab
        exact ⟨(k + 1 : ℕ), by simpa only [zpow_natCast, pow_succ', Equiv.Perm.mul_apply] using h⟩
  refine ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.1.ne'
  rw [hk, pow_succ', Equiv.Perm.mul_apply, hbefore k (by omega)]
  change swap a b (p ((p ^ k) a)) = b
  have hx := hn.2
  rw [hk, pow_succ', Equiv.Perm.mul_apply] at hx
  rw [hx, swap_apply_left]

/-- Splicing two distinct rotation cycles merges exactly those two cycles. -/
theorem orbit_card_splice (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    Nat.card (Orbits (swap a b * p)) + 1 = Nat.card (Orbits p) := by
  classical
  let q := swap a b * p
  have hq : orbit q a = orbit q b := Quotient.sound (sameCycle_after_splice p hab)
  have he (x : α) : orbit q (p x) = orbit q x := by
    have hs := orbit_step q x
    change orbit q (swap a b (p x)) = orbit q x at hs
    by_cases ha : p x = a
    · simp only [ha, swap_apply_left] at hs
      rw [ha, hq, hs]
    · by_cases hb : p x = b
      · simp only [hb, swap_apply_right] at hs
        rw [hb, ← hq, hs]
      · rwa [swap_apply_of_ne_of_ne ha hb] at hs
  have hlabel : ∀ x y : α, orbit p x = orbit p y → orbit q x = orbit q y :=
    fun _ _ h => label_constant p (orbit q) he (Quotient.exact h)
  have hi : Function.Injective (swapOrbitMap p a b) := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro h
        have hs : swapLabel p a b x = swapLabel p a b y := congrArg Subtype.val h
        rcases collapse_eq hs with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact hlabel _ _ hxy
        · exact (hlabel _ _ hxa).trans (hq.trans (hlabel _ _ hyb).symm)
        · exact (hlabel _ _ hxb).trans (hq.symm.trans (hlabel _ _ hya).symm)
  have h := Nat.card_congr (Equiv.ofBijective _ ⟨hi, swapOrbitMap_surjective p a b⟩)
  rw [h, range_swapLabel]
  exact collapse_range_exact (fun h => hab (Quotient.exact h))

/-- Merge rotation cycles within each vertex fiber. The number of faces lost is
at most the number of merged rotation cycles. -/
theorem merge_labeled_orbits {β : Type*} [Finite β] (tag : α → β)
    (hs : Function.Surjective tag) (r rev : Perm α) (hr : ∀ x, tag (r x) = tag x) :
    ∃ merged : Perm α, (∀ x y, merged.SameCycle x y ↔ tag x = tag y) ∧
    Nat.card (Orbits (r * rev)) ≤ Nat.card (Orbits (merged * rev)) +
      (Nat.card (Orbits r) - Nat.card β) := by
  classical
  have hsize (p : Perm α) (hp : ∀ x, tag (p x) = tag x) : Nat.card β ≤ Nat.card (Orbits p) := by
    let f : Orbits p → β := Quotient.lift tag (fun _ _ h => label_constant p tag hp h)
    refine Nat.card_le_card_of_surjective f ?_
    intro b
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨orbit p a, rfl⟩
  generalize hn : Nat.card (Orbits r) = n
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases good : ∀ x y, tag x = tag y → r.SameCycle x y
    · refine ⟨r, fun x y => ⟨label_constant r tag hr, good x y⟩, ?_⟩
      exact Nat.le_add_right _ _
    · push Not at good
      obtain ⟨a, b, ht, hab⟩ := good
      let q := swap a b * r
      have hq : ∀ x, tag (q x) = tag x := by
        intro x
        rw [show q x = swap a b (r x) from rfl, ← hr x]
        by_cases ha : r x = a
        · simp [ha, ht]
        · by_cases hb : r x = b
          · simp [hb, ht]
          · rw [swap_apply_of_ne_of_ne ha hb]
      have hqsize : Nat.card (Orbits q) + 1 = n := (orbit_card_splice r hab).trans hn
      obtain ⟨s, hrot, hfaces⟩ := ih (Nat.card (Orbits q)) (by omega) q hq rfl
      have hstep := orbit_card_le_swap_add_one (r * rev) a b
      rw [← mul_assoc] at hstep
      change Nat.card (Orbits (r * rev)) ≤ Nat.card (Orbits (q * rev)) + 1 at hstep
      refine ⟨s, hrot, ?_⟩
      have hmin := hsize q hq
      omega

end Splice
end JohnsonGenusOrbitSplicing

namespace JohnsonGenusCliqueDarts

open OMA.S_mo_106746 Equiv Equiv.Perm Finset SimpleGraph

abbrev Core (n k : ℕ) := Vertex n (k - 1)
abbrev CliqueVertex {n k : ℕ} (c : Core n k) := ↥c.valᶜ
abbrev Clique {n k : ℕ} (c : Core n k) := (⊤ : SimpleGraph (CliqueVertex c))
abbrev SplitDart (n k : ℕ) := Σ c : Core n k, (Clique c).Dart

def extend {n k : ℕ} (hk : 0 < k) (c : Core n k) (a : CliqueVertex c) : Vertex n k :=
  ⟨insert a.val c.val, by
    rw [card_insert_of_notMem (mem_compl.mp a.property), c.property]
    omega⟩

private theorem extend_inter {n k : ℕ} (hk : 0 < k) (c : Core n k)
    {a b : CliqueVertex c} (hab : a ≠ b) : (extend hk c a).val ∩ (extend hk c b).val = c.val := by
  have hn : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  ext x
  simp only [extend, mem_inter, mem_insert]
  grind

private theorem extend_injective {n k : ℕ} (hk : 0 < k) (c : Core n k) :
    Function.Injective (extend hk c) := by
  intro a b h
  apply Subtype.ext
  have hin : a.val ∈ (extend hk c b).val := h ▸ mem_insert_self _ _
  exact (mem_insert.mp hin).resolve_right (mem_compl.mp a.property)

def toDart {n k : ℕ} (hk : 0 < k) (d : SplitDart n k) : (johnson n k).Dart := by
  let a := d.2.fst
  let b := d.2.snd
  have hab : a ≠ b := d.2.adj
  refine ⟨(extend hk d.1 a, extend hk d.1 b), ?_⟩
  change extend hk d.1 a ≠ extend hk d.1 b ∧ ((extend hk d.1 a).val ∩ (extend hk d.1 b).val).card + 1 = k
  refine ⟨(extend_injective hk d.1).ne hab, ?_⟩
  rw [extend_inter hk d.1 hab, d.1.property]
  omega

@[simp] theorem toDart_symm {n k : ℕ} (hk : 0 < k) (d : SplitDart n k) :
    toDart hk ⟨d.1, d.2.symm⟩ = (toDart hk d).symm := by
  exact SimpleGraph.Dart.ext _ _ rfl

private theorem core_recovers {n k : ℕ} (hk : 0 < k) (d : SplitDart n k) :
    (toDart hk d).fst.val ∩ (toDart hk d).snd.val = d.1.val :=
  extend_inter hk d.1 d.2.adj

private theorem toDart_injective {n k : ℕ} (hk : 0 < k) : Function.Injective (toDart (n := n) hk) := by
  rintro ⟨c, d⟩ ⟨e, f⟩ h
  have hcore : c = e := Subtype.ext (by
    rw [← core_recovers hk (⟨c, d⟩ : SplitDart n k), h, core_recovers])
  subst e
  have h₁ : d.fst = f.fst := (extend_injective hk c) (congrArg (fun d => d.fst) h)
  have h₂ : d.snd = f.snd := (extend_injective hk c) (congrArg (fun d => d.snd) h)
  exact congrArg (Sigma.mk c) (SimpleGraph.Dart.ext _ _ (Prod.ext h₁ h₂))

private theorem toDart_surjective {n k : ℕ} (hk : 0 < k) : Function.Surjective (toDart (n := n) hk) := by
  intro d
  have hinter := d.adj.2
  have h₁ := card_sdiff_add_card_inter d.fst.val d.snd.val
  have h₂ := card_sdiff_add_card_inter d.snd.val d.fst.val
  rw [inter_comm d.snd.val d.fst.val] at h₂
  have hfst := d.fst.property
  have hsnd := d.snd.property
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (d.fst.val \ d.snd.val).card = 1 by omega)
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (d.snd.val \ d.fst.val).card = 1 by omega)
  let c : Core n k := ⟨d.fst.val ∩ d.snd.val, by omega⟩
  have hxa : a ∈ d.fst.val ∧ a ∉ d.snd.val := mem_sdiff.mp (ha ▸ mem_singleton_self _)
  have hxb : b ∈ d.snd.val ∧ b ∉ d.fst.val := mem_sdiff.mp (hb ▸ mem_singleton_self _)
  let x : CliqueVertex c := ⟨a, mem_compl.mpr fun h => hxa.2 (mem_inter.mp h).2⟩
  let y : CliqueVertex c := ⟨b, mem_compl.mpr fun h => hxb.2 (mem_inter.mp h).1⟩
  have hxy : x ≠ y := by
    intro h
    have heq : a = b := congrArg Subtype.val h
    exact hxb.2 (heq ▸ hxa.1)
  have hex (u : Fin n) : u ∈ d.fst.val ∧ u ∉ d.snd.val ↔ u = a := by
    rw [← mem_sdiff, ha, mem_singleton]
  have hey (u : Fin n) : u ∈ d.snd.val ∧ u ∉ d.fst.val ↔ u = b := by
    rw [← mem_sdiff, hb, mem_singleton]
  refine ⟨⟨c, ⟨(x, y), hxy⟩⟩, SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · change insert a (d.fst.val ∩ d.snd.val) = d.fst.val
    ext u
    simp only [mem_insert, mem_inter]
    grind
  · change insert b (d.fst.val ∩ d.snd.val) = d.snd.val
    ext u
    simp only [mem_insert, mem_inter]
    grind

/-- Each Johnson dart belongs to the clique indexed by its endpoints' intersection. -/
noncomputable def dartEquiv {n k : ℕ} (hk : 0 < k) :
    SplitDart n k ≃ (johnson n k).Dart :=
  Equiv.ofBijective (toDart hk) ⟨toDart_injective hk, toDart_surjective hk⟩

theorem cliqueVertex_card {n k : ℕ} (c : Core n k) :
    Nat.card (CliqueVertex c) = n - (k - 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_compl, Fintype.card_fin, c.property]

end JohnsonGenusCliqueDarts

namespace JohnsonGenusCliqueGluing

open OMA.S_mo_106746 JohnsonGenusCliqueDarts JohnsonGenusOrbitSplicing
  Equiv Equiv.Perm Finset SimpleGraph

private abbrev Complete (s : ℕ) := (⊤ : SimpleGraph (Fin s))

private noncomputable def cliqueIso {n k : ℕ} (c : Core n k) : Clique c ≃g Complete (n - (k - 1)) where
  toEquiv := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, cliqueVertex_card])
  map_rel_iff' := by simp

private def singleVertex {n : ℕ} (i : Fin n) : Vertex n 1 := ⟨{i}, card_singleton _⟩

private noncomputable def rankOneIso (n : ℕ) : Complete n ≃g johnson n 1 where
  toEquiv := Equiv.ofBijective singleVertex ⟨
    fun _ _ h => singleton_inj.mp (congrArg Subtype.val h),
    fun v => by obtain ⟨i, hi⟩ := card_eq_one.mp v.property; exact ⟨i, Subtype.ext hi.symm⟩⟩
  map_rel_iff' := by
    intro a b
    change (singleVertex a ≠ singleVertex b ∧ (({a} : Finset (Fin n)) ∩ {b}).card + 1 = 1) ↔ a ≠ b
    refine ⟨fun h hab => h.1 (congrArg singleVertex hab), fun h => ⟨?_, ?_⟩⟩
    · exact fun he => h (singleton_inj.mp (congrArg Subtype.val he))
    · simp [h]

private theorem rankOne_upper {n : ℕ} (hn : 0 < n) :
    genus n 1 + n.choose (1-1) ≤
    n.choose (1-1) * orientableGenus (Complete (n-1+1)) + (1-1)*n.choose 1 + 1 := by
  rw [show n - 1 + 1 = n by omega]
  unfold genus
  rw [← JohnsonGenusTransport.genus_iso (rankOneIso n)]
  simp

private theorem completeRotation {s : ℕ} (hs : 3 ≤ s) :
    ∃ (r : Perm (Complete s).Dart) (e : ℕ), isRotation (Complete s) r ∧
      Nat.card (Complete s).Dart = 2 * e ∧
      2 + e = 2 * orientableGenus (Complete s) + s + faces (Complete s) r := by
  have hd : ∀ v : Fin s, (Complete s).degree v = s - 1 := by
    intro v
    simp
  have hdegree (v : Fin s) : 2 ≤ (Complete s).degree v := by rw [hd]; omega
  have hcard : Nat.card (Complete s).Dart = s * (s - 1) := by
    rw [Nat.card_eq_fintype_card, (Complete s).dart_card_eq_sum_degrees]
    simp [hd]
  have hver : Nat.card (Fin s) = s := Nat.card_fin s
  have hnum : 6 * Nat.card (Fin s) ≤ Nat.card (Complete s).Dart + 12 := by
    rw [hver, hcard]
    have hs₁ : 2 ≤ 1 * (s - 1) := by omega
    simpa using JohnsonGenusEuler.johnson_numeric s 1 hs₁
  have hpos : Nat.card (Complete s).Dart ≠ 0 := by
    rw [hcard]
    exact (Nat.mul_pos (by omega) (by omega)).ne'
  obtain ⟨r, hr, he⟩ := JohnsonGenusEuler.rotation_at_genus (Complete s) hdegree hnum hpos
  obtain ⟨e, hD, _⟩ := JohnsonGenusEuler.rotation_parity (Complete s) hdegree hr
  rw [hD, Nat.mul_div_cancel_left _ (by decide : 0 < 2), hver] at he
  exact ⟨r, e, hr, hD, he⟩

private abbrev CommonDarts (n k : ℕ) := Σ _ : Core n k, (Complete (n - (k - 1))).Dart

private noncomputable def commonDartEquiv {n k : ℕ} (hk : 0 < k) :
    CommonDarts n k ≃ (johnson n k).Dart :=
  (Equiv.sigmaCongrRight fun c => (JohnsonGenusTransport.dartEquiv (cliqueIso c)).symm).trans
    (JohnsonGenusCliqueDarts.dartEquiv hk)

private theorem commonDartEquiv_tail {n k : ℕ} (hk : 0 < k) (c : Core n k)
    (d : (Complete (n - (k - 1))).Dart) :
    (commonDartEquiv hk ⟨c, d⟩).fst = extend hk c ((cliqueIso c).symm d.fst) := rfl

private theorem commonDartEquiv_reverse {n k : ℕ} (hk : 0 < k) (c : Core n k)
    (d : (Complete (n - (k - 1))).Dart) :
    commonDartEquiv hk ⟨c, d.symm⟩ = (commonDartEquiv hk ⟨c, d⟩).symm :=
  toDart_symm hk ⟨c, (JohnsonGenusTransport.dartEquiv (cliqueIso c)).symm d⟩

private theorem commonDarts_card {n k : ℕ} : Nat.card (CommonDarts n k) =
    n.choose (k-1) * Nat.card (Complete (n - (k - 1))).Dart := by
  rw [Nat.card_sigma]
  simp only [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    JohnsonGenusDartCount.vertex_card]

private theorem clique_upper {n k : ℕ} (hk : k ≤ n) (hk₂ : 2 ≤ k) (hhalf : k ≤ n-k) :
    genus n k + n.choose (k-1) ≤
    n.choose (k-1) * orientableGenus (Complete (n-k+1)) + (k-1)*n.choose k + 1 := by
  classical
  let G := johnson n k
  let s := n - (k-1)
  let K := Complete s
  let b := n.choose (k-1)
  let v := n.choose k
  have hk₀ : 0 < k := by omega
  have hs : 3 ≤ s := by dsimp [s]; omega
  have hs' : s = n-k+1 := by dsimp [s]; omega
  have hmul : b*s = k*v := by
    have h := Nat.choose_succ_right_eq n (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    simpa [b,s,v,Nat.mul_comm k] using h.symm
  let _ : DecidableRel G.Adj := JohnsonGenusDartCount.johnsonDecidableRel n k
  let E := commonDartEquiv (n := n) hk₀
  obtain ⟨rot, e₀, hrot, hd₀, hEuler₀⟩ := completeRotation hs
  let P := Equiv.Perm.sigmaCongrRightHom (fun _ : Core n k => K.Dart)
  let R := E.permCongrHom (P (fun _ => rot))
  have hp (d : G.Dart) : (R d).fst = d.fst := by
    obtain ⟨⟨c, x⟩, rfl⟩ := E.surjective d
    simp only [R, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change (E ⟨c, rot x⟩).fst = (E ⟨c, x⟩).fst
    rw [commonDartEquiv_tail, commonDartEquiv_tail]
    have he := (hrot (rot x) x).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))
    rw [he]
  have hrev : E.permCongrHom (P (fun _ => reverseDart K)) = reverseDart G := by
    apply Equiv.ext
    intro d
    obtain ⟨⟨c, x⟩, rfl⟩ := E.surjective d
    simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change E ⟨c, x.symm⟩ = (E ⟨c, x⟩).symm
    exact commonDartEquiv_reverse hk₀ c x
  have hC : Nat.card (Orbits R) = b*s := by
    change Nat.card (Orbits (E.permCongrHom (P (fun _ => rot)))) = _
    rw [orbit_card_congr, sigma_orbit_card]
    have hvert : Nat.card (Orbits rot) = s := by
      rw [orbit_card_of_labels rot (fun d => d.fst) hrot, Nat.card_fin]
      intro u
      let z : Fin s := ⟨0, by omega⟩
      let w : Fin s := ⟨1, by omega⟩
      by_cases h : u = z
      · refine ⟨⟨(u,w), ?_⟩, rfl⟩
        rw [h]
        exact fun e => by have e' := congrArg Fin.val e; simp [z,w] at e'
      · exact ⟨⟨(u,z), h⟩, rfl⟩
    simp only [hvert, sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      JohnsonGenusDartCount.vertex_card, b]
  have hF : faces G R = b * faces K rot := by
    change Nat.card (Orbits (R * reverseDart G)) = _
    rw [← hrev]
    change Nat.card (Orbits (E.permCongrHom (P (fun _ => rot)) * E.permCongrHom (P (fun _ => reverseDart K)))) = _
    rw [← map_mul, orbit_card_congr, ← map_mul, sigma_orbit_card]
    change (∑ _ : Core n k, faces K rot) = _
    simp only [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      JohnsonGenusDartCount.vertex_card, b]
  have hV : Nat.card (Vertex n k) = v := JohnsonGenusDartCount.vertex_card n k
  have hD : Nat.card G.Dart = 2 * (b*e₀) := by
    rw [← Nat.card_congr E, commonDarts_card, hd₀, Nat.mul_left_comm]
  have hd' : 2 ≤ k * (n-k) := by
    exact hk₂.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hnum : 6 * Nat.card (Vertex n k) ≤ Nat.card G.Dart + 12 := by
    rw [hV, JohnsonGenusDartCount.dart_card]
    exact JohnsonGenusEuler.johnson_numeric n k hd'
  have hpos : Nat.card G.Dart ≠ 0 := by
    rw [JohnsonGenusDartCount.dart_card]
    exact (Nat.mul_pos (Nat.choose_pos hk) (zero_lt_two.trans_le hd')).ne'
  have hdegree (z : Vertex n k) : 2 ≤ G.degree z := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      JohnsonGenusDartCount.neighbor_card]
    exact hd'
  have hsurj : Function.Surjective (fun (d : G.Dart) => d.fst) := by
    intro z
    have h := Finset.card_pos.mp (show 0 < (G.neighborFinset z).card from by
      rw [G.card_neighborFinset_eq_degree]; exact zero_lt_two.trans_le (hdegree z))
    obtain ⟨w, hw⟩ := h
    exact ⟨⟨(z,w), (G.mem_neighborFinset z w).mp hw⟩, rfl⟩
  obtain ⟨whole, hwhole, hdiff⟩ := merge_labeled_orbits (fun (d : G.Dart) => d.fst) hsurj R (reverseDart G) hp
  change faces G R ≤ faces G whole + (Nat.card (Orbits R) - Nat.card (Vertex n k)) at hdiff
  rw [hF, hC, hV, hmul] at hdiff
  have hdiff' : b * faces K rot ≤ faces G whole + (k-1)*v := by
    have hsub : k*v - v = (k-1)*v := by
      calc
        k*v - v = k*v - 1*v := by rw [one_mul]
        _ = (k-1)*v := (Nat.sub_mul _ _ _).symm
    rwa [hsub] at hdiff
  obtain ⟨g, hg⟩ := JohnsonGenusEuler.realizes_rotation G hdegree hnum hwhole
  have hle : genus n k ≤ g := by
    change orientableGenus G ≤ g
    unfold orientableGenus
    rw [if_neg hpos]
    exact Nat.sInf_le ⟨whole, hwhole, hg⟩
  rw [hD, Nat.mul_div_cancel_left _ (by decide : 0 < 2), hV] at hg
  have hscaled : 2*b + b*e₀ = 2*(b*orientableGenus K) + b*s + b*faces K rot := by
    calc
      2*b + b*e₀ = b*(2+e₀) := by ring
      _ = b*(2*orientableGenus K+s+faces K rot) := congrArg (b * ·) hEuler₀
      _ = _ := by ring
  have hkv : k*v = (k-1)*v+v := by
    calc
      k*v = ((k-1)+1)*v := by rw [Nat.sub_add_cancel hk₀]
      _ = _ := by rw [Nat.add_mul, one_mul]
  rw [hmul, hkv] at hscaled
  have result : genus n k + b ≤ b * orientableGenus K + (k-1)*v+1 := by omega
  rw [← hs']
  exact result

theorem johnson_upper (n k : ℕ) (hk : k ≤ n) :
    let t := min k (n-k)
    0 < t → genus n k + n.choose (t-1) ≤
    n.choose (t-1) * orientableGenus (Complete (n-t+1)) + (t-1)*n.choose t + 1 := by
  let t := min k (n-k)
  change 0 < t → genus n k + n.choose (t-1) ≤
    n.choose (t-1) * orientableGenus (Complete (n-t+1)) + (t-1)*n.choose t + 1
  intro ht
  have ht₁ : t ≤ n := (min_le_left _ _).trans hk
  have ht₂ : t ≤ n-t := by
    have ha : t ≤ k := min_le_left _ _
    have hb : t ≤ n-k := min_le_right _ _
    omega
  have heq : genus n k = genus n t := by
    rcases le_total k (n-k) with h | h
    · simp only [t, min_eq_left h]
    · simp only [t, min_eq_right h]
      exact JohnsonGenusTransport.genus_iso (JohnsonGenusTransport.johnson_complement hk)
  rw [heq]
  by_cases h : t = 1
  · rw [h]
    exact rankOne_upper (ht.trans_le ht₁)
  · exact clique_upper ht₁ (show 2 ≤ t by omega) ht₂


end JohnsonGenusCliqueGluing

theorem OMA.solution : OMA.R_mo_106746_R1.H3 := JohnsonGenusCliqueGluing.johnson_upper

