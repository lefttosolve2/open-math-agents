import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Step Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1
-- Credit: @MykhailoDmytriakha

/-! Brauer–Fowler-type bound: a nonabelian finite simple group with an involution `t₀` has a proper subgroup of index at most `|C(t₀)|²` whose index factorial is divisible by `2|S|`. -/

open ConjClasses

namespace OMA.BrauerFowlerStep

variable {G : Type*} [Group G] [Finite G]

private abbrev C (z : G) := Subgroup.centralizer ({z} : Set G)

private theorem classSize (z : G) :
    Nat.card (ConjClasses.mk z).carrier = (C z).index := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ConjClasses.card_carrier, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ← Subgroup.nat_card_centralizer_nat_card_stabilizer]
  exact (Nat.eq_div_of_mul_eq_right Nat.card_pos.ne' (C z).card_mul_index).symm

private theorem sumFiberCards {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y) :
    Nat.card X = ∑ y : Y, Nat.card {x : X // f x = y} := by
  classical
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

/-- For a fixed product, the first coordinates of the pairs lie in a coset of its centralizer. -/
private theorem fiberProduct_le (X : Set G) (hinv : ∀ a : X, (a : G)⁻¹ = a) (z : G) :
    Nat.card {v : X × X // (v.1 : G) * v.2 = z} ≤ Nat.card (C z) := by
  classical
  let F := {v : X × X // (v.1 : G) * v.2 = z}
  cases isEmpty_or_nonempty F with
  | inl h =>
    change Nat.card F ≤ _
    rw [Nat.card_eq_zero.mpr (Or.inl h)]
    exact Nat.zero_le _
  | inr h =>
    let v₀ : F := Classical.choice h
    have invs (v : F) : (v.val.1 : G) * z = z⁻¹ * v.val.1 := by
      let a : G := v.val.1
      let b : G := v.val.2
      have hab : a * b = z := v.property
      have ha : a⁻¹ = a := hinv v.val.1
      have hb : b⁻¹ = b := hinv v.val.2
      have haa : a * a = 1 := by simpa only [ha] using inv_mul_cancel a
      change a * z = z⁻¹ * a
      rw [← hab, mul_inv_rev, ha, hb, ← mul_assoc a, mul_assoc b, haa, one_mul, mul_one]
    let f (v : F) : C z := ⟨(v₀.val.1 : G) * v.val.1, by
      rw [Subgroup.mem_centralizer_singleton_iff]
      have h₀ : (v₀.val.1 : G) * z⁻¹ = z * v₀.val.1 := by
        calc
          _ = z * ((z⁻¹ * (v₀.val.1 : G)) * z⁻¹) := by group
          _ = _ := by rw [← invs v₀]; group
      symm
      calc
        z * ((v₀.val.1 : G) * v.val.1) = ((v₀.val.1 : G) * z⁻¹) * v.val.1 := by
          rw [← mul_assoc, h₀]
        _ = ((v₀.val.1 : G) * v.val.1) * z := by rw [mul_assoc, ← invs v, ← mul_assoc]⟩
    apply Nat.card_le_card_of_injective f
    intro v w e
    have hfirst : (v.val.1 : G) = w.val.1 :=
      mul_left_cancel (congrArg (fun a : C z => (a : G)) e)
    have hsecond : (v.val.2 : G) = w.val.2 :=
      mul_left_cancel (by simpa only [hfirst] using v.property.trans w.property.symm)
    exact Subtype.ext (Prod.ext (Subtype.ext hfirst) (Subtype.ext hsecond))

/-- Summing over a conjugacy class gives at most one group order of pairs. -/
private theorem classFiber_le (X : Set G) (hinv : ∀ a : X, (a : G)⁻¹ = a)
    (q : ConjClasses G) :
    Nat.card {v : X × X // ConjClasses.mk ((v.1 : G) * v.2) = q} ≤ Nat.card G := by
  classical
  let F := {v : X × X // ConjClasses.mk ((v.1 : G) * v.2) = q}
  let p (v : F) : q.carrier := ⟨(v.val.1 : G) * v.val.2, mem_carrier_iff_mk_eq.mpr v.property⟩
  let := Fintype.ofFinite q.carrier
  have horder (z : q.carrier) : Nat.card q.carrier * Nat.card (C (z : G)) = Nat.card G := by
    have he : Nat.card q.carrier = (C (z : G)).index :=
      (congrArg (fun j : ConjClasses G => Nat.card j.carrier)
        (mem_carrier_iff_mk_eq.mp z.property)).symm.trans (classSize _)
    rw [he]
    exact (C (z : G)).index_mul_card
  have hconst (z w : q.carrier) : Nat.card (C (z : G)) = Nat.card (C (w : G)) :=
    have : Nonempty q.carrier := ⟨z⟩
    Nat.eq_of_mul_eq_mul_left Nat.card_pos ((horder z).trans (horder w).symm)
  obtain ⟨w, hw⟩ := q.exists_rep
  let w' : q.carrier := ⟨w, mem_carrier_iff_mk_eq.mpr hw⟩
  rw [sumFiberCards p]
  calc
    _ ≤ ∑ _ : q.carrier, Nat.card (C w) := by
      apply Finset.sum_le_sum
      intro z _
      rw [← hconst z w']
      apply le_trans _ (fiberProduct_le X hinv (z : G))
      refine Nat.card_le_card_of_injective
        (fun (v : {v : F // p v = z}) => (⟨v.val.val, ?_⟩ :
          {v : X × X // (v.1 : G) * v.2 = z})) ?_
      · exact congrArg (fun u : q.carrier => (u : G)) v.property
      · intro v w h
        have he := congrArg (fun z : {v : X × X // (v.1 : G) * v.2 =
          (z : G)} => z.val) h
        exact Subtype.ext (Subtype.ext he)
    _ = Nat.card G := by simpa [← Nat.card_eq_fintype_card] using horder w'

omit [Finite G] in
private theorem center_eq_bot [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) :
    Subgroup.center G = ⊥ := by
  rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exact (hnc (isMulCommutative_iff.mpr fun a b =>
      (Subgroup.mem_center_iff.mp (h.symm ▸ Subgroup.mem_top a) b).symm)).elim

omit [Finite G] in
private theorem centerProper [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) {z : G}
    (hz : z ≠ 1) : C z ≠ ⊤ := by
  intro h
  have hz' := Subgroup.centralizer_eq_top_iff_subset.mp h (Set.mem_singleton z)
  exact hz (Subgroup.mem_bot.mp (center_eq_bot hnc ▸ hz'))

private theorem smallIndex [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G)
    (t : G) (ht : orderOf t = 2) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ Nat.card (C t) ^ 2 := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (ConjClasses G)
  let (q : ConjClasses G) := Fintype.ofFinite q.carrier
  let X := (ConjClasses.mk t).carrier
  let N := Nat.card G
  let M := Nat.card X
  let c := Nat.card (C t)
  let S := Finset.univ.erase (1 : ConjClasses G)
  let k := S.card
  have hMc : M * c = N := by
    change Nat.card (ConjClasses.mk t).carrier * _ = _
    rw [classSize]
    exact (C t).index_mul_card
  have : Nonempty X := ⟨⟨t, mem_carrier_mk⟩⟩
  have hM : 0 < M := Nat.card_pos
  have hsq : t * t = 1 := by simpa [ht, pow_two] using pow_orderOf_eq_one t
  have htne : t ≠ 1 := by rintro rfl; simp at ht
  have hinv (a : X) : (a : G)⁻¹ = a := by
    have ha : IsConj t (a : G) := a.property
    obtain ⟨u, hu⟩ := isConj_iff.1 ha
    have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right hsq
    rw [← hu, mul_inv_rev, mul_inv_rev, inv_inv, htinv]
    group
  let p (v : X × X) := ConjClasses.mk ((v.1 : G) * v.2)
  let b (q : ConjClasses G) := Nat.card {v : X × X // p v = q}
  have hdiag : b 1 ≤ M := by
    refine Nat.card_le_card_of_injective (fun (v : {v : X × X // p v = 1}) => v.val.1) ?_
    have eq (v : {v : X × X // p v = 1}) : v.val.1 = v.val.2 := by
      have hc : IsConj ((v.val.1 : G) * v.val.2) 1 := mk_eq_mk_iff_isConj.mp v.property
      have hp : (v.val.1 : G) * v.val.2 = 1 := isConj_one_left.mp hc
      exact Subtype.ext ((hinv v.val.1).symm.trans (inv_eq_of_mul_eq_one_right hp))
    intro v w hh
    exact Subtype.ext (Prod.ext hh ((eq v).symm.trans (hh.trans (eq w))))
  have pairs : M * M ≤ M + k * N := by
    have hp : M * M = ∑ q : ConjClasses G, b q := by
      simpa only [Nat.card_prod] using sumFiberCards p
    rw [hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ConjClasses G))]
    refine Nat.add_le_add hdiag ?_
    calc
      _ ≤ ∑ _ ∈ S, N := Finset.sum_le_sum (fun q _ => classFiber_le X hinv q)
      _ = _ := by simp [k]
  -- The identity fiber has at most M pairs, and the other k fibers have at most N each.
  have mkBound : M ≤ 1 + k * c := by
    apply Nat.le_of_mul_le_mul_left _ hM
    calc
      M * M ≤ M + k * N := pairs
      _ = M * (1 + k * c) := by rw [← hMc]; ring
  by_contra! h
  have classBig (q : ConjClasses G) (hq : q ∈ S) : c ^ 2 + 1 ≤ Nat.card q.carrier := by
    obtain ⟨z, rfl⟩ := q.exists_rep
    have hz : z ≠ 1 := fun hz => (Finset.mem_erase.mp hq).1 (by rw [hz]; rfl)
    rw [classSize]
    exact h _ (centerProper hnc hz)
  have hOne : Nat.card (ConjClasses.carrier (1 : ConjClasses G)) = 1 := by
    have hs : ConjClasses.carrier (1 : ConjClasses G) = ({1} : Set G) := by
      ext a
      simp [mem_carrier_iff_mk_eq, ConjClasses.one_eq_mk_one, mk_eq_mk_iff_isConj]
    rw [hs]
    simp
  -- Every nonidentity class would have at least c² + 1 elements by the contrary hypothesis.
  have hsum : 1 + k * (c ^ 2 + 1) ≤ N := by
    have he : (∑ q : ConjClasses G, Nat.card q.carrier) = N := by
      simpa only [N, Nat.card_eq_fintype_card, ← Set.toFinset_card] using
        sum_conjClasses_card_eq_card G
    rw [← he, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ConjClasses G)), hOne]
    apply Nat.add_le_add_left
    simpa [k] using (Finset.sum_le_sum classBig)
  have hhigh : N ≤ c + k * c ^ 2 := by
    rw [← hMc]
    simpa only [Nat.add_mul, one_mul, mul_assoc, pow_two] using
      Nat.mul_le_mul_right c mkBound
  have hkc : k < c := by simp only [Nat.mul_add, mul_one] at hsum; omega
  have hbig : c ^ 2 + 1 ≤ M := by
    rw [show M = (C t).index from classSize t]
    exact h _ (centerProper hnc htne)
  have hpositive : 0 < c := Nat.card_pos
  have hlt : k * c < c ^ 2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_right hkc hpositive
  omega

private theorem doubleCard_dvd_indexFactorial [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (H : Subgroup G) (hH : H ≠ ⊤) : 2 * Nat.card G ∣ H.index.factorial := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  -- The coset action is faithful and its sign is trivial by simplicity.
  let f := MulAction.toPermHom G (G ⧸ H)
  have hcore : H.normalCore = ⊥ := by
    rcases H.normalCore_normal.eq_bot_or_eq_top with h | h
    · exact h
    · exact (hH (top_unique (h ▸ H.normalCore_le))).elim
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker ▸ hcore)
  have hsign : (Equiv.Perm.sign.comp f).ker = ⊤ := by
    rcases (MonoidHom.normal_ker (Equiv.Perm.sign.comp f)).eq_bot_or_eq_top with h | h
    · have hinj := (MonoidHom.ker_eq_bot_iff (Equiv.Perm.sign.comp f)).mp h
      exact (hnc (isMulCommutative_iff.mpr fun a b => hinj (by simp [mul_comm]))).elim
    · exact h
  let f' : G →* alternatingGroup (G ⧸ H) :=
    f.codRestrict _ (fun g => by
      change Equiv.Perm.sign (f g) = 1
      have hg : g ∈ (Equiv.Perm.sign.comp f).ker := hsign.symm ▸ Subgroup.mem_top g
      exact (Equiv.Perm.sign.comp f).mem_ker.mp hg)
  have hdiv : Nat.card G ∣ Nat.card (alternatingGroup (G ⧸ H)) := by
    have hf' : Function.Injective f' := fun _ _ h => hf (congrArg Subtype.val h)
    rw [Nat.card_congr (MonoidHom.ofInjective hf').toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  have : Nontrivial (G ⧸ H) :=
    Finite.one_lt_card_iff_nontrivial.mp (H.one_lt_index_of_ne_top hH)
  rw [H.index_eq_card, ← Nat.card_perm, ← two_mul_nat_card_alternatingGroup]
  exact Nat.mul_dvd_mul_left _ hdiv

theorem brauerFowlerAntecedent :
    ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], ¬ IsMulCommutative G →
    ∀ t₀ : G, orderOf t₀ = 2 →
      ∃ H : Subgroup G, H ≠ ⊤ ∧
        H.index ≤ Nat.card (Subgroup.centralizer ({t₀} : Set G)) ^ 2 ∧
        2 * Nat.card G ∣ H.index.factorial := by
  intro G _ _ _ hnc t ht
  obtain ⟨H, hp, hi⟩ := smallIndex hnc t ht
  exact ⟨H, hp, hi, doubleCard_dvd_indexFactorial hnc H hp⟩

end OMA.BrauerFowlerStep


theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro S _ _ _ hnc t ht
  exact OMA.BrauerFowlerStep.brauerFowlerAntecedent S hnc t ht
