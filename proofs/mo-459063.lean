import OMAStatements.S_mo_459063
import Mathlib

namespace Mo459063

open OMA.S_mo_459063
open scoped BigOperators Classical

private lemma exists_primBase_pow (d : ℕ) (hd : 2 ≤ d) :
    ∃ b k : ℕ, IsPrimitiveBase b ∧ 1 ≤ k ∧ b ^ k = d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hprim : IsPrimitiveBase d
    · exact ⟨d, 1, hprim, le_refl 1, pow_one d⟩
    · simp only [IsPrimitiveBase, hd, true_and, not_forall, Classical.not_not] at hprim
      rcases hprim with ⟨a, k, ha, hk, hak⟩
      have had : a < d := by
        have h1 : a < a ^ 2 := by nlinarith
        have h2 : a ^ 2 ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk
        omega
      rcases ih a had ha with ⟨b, r, hb, hr, hbr⟩
      refine ⟨b, r * k, hb, by nlinarith, ?_⟩
      rw [pow_mul, hbr, hak]

private lemma coprime_exp_eq_one {b₁ b₂ k₁ k₂ : ℕ}
    (hb₁ : IsPrimitiveBase b₁) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (heq : b₁ ^ k₁ = b₂ ^ k₂) : k₂ / Nat.gcd k₁ k₂ = 1 := by
  set g := Nat.gcd k₁ k₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k₂ (by omega)
  set u₁ := k₁ / g
  set u₂ := k₂ / g
  have hgu₁ : g * u₁ = k₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ k₂)
  have hgu₂ : g * u₂ = k₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ k₂)
  have hu₂_pos : 1 ≤ u₂ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k₁ k₂)) hg
  have hcop : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hg
  have hdvd : ∀ p : ℕ, u₂ ∣ b₁.factorization p := by
    intro p
    have hf : (b₁ ^ k₁).factorization p = (b₂ ^ k₂).factorization p := by rw [heq]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hf
    have hmul : g * (u₁ * b₁.factorization p) = g * (u₂ * b₂.factorization p) := by
      calc g * (u₁ * b₁.factorization p) = (g * u₁) * b₁.factorization p := by ring
        _ = k₁ * b₁.factorization p := by rw [hgu₁]
        _ = k₂ * b₂.factorization p := hf
        _ = (g * u₂) * b₂.factorization p := by rw [hgu₂]
        _ = g * (u₂ * b₂.factorization p) := by ring
    have hcancel : u₁ * b₁.factorization p = u₂ * b₂.factorization p :=
      Nat.eq_of_mul_eq_mul_left hg hmul
    have hd : u₂ ∣ u₁ * b₁.factorization p := ⟨b₂.factorization p, hcancel⟩
    exact hcop.symm.dvd_of_dvd_mul_left hd
  set a := ∏ p ∈ b₁.factorization.support, p ^ (b₁.factorization p / u₂)
  have hapow : a ^ u₂ = b₁ := by
    dsimp only [a]
    rw [← Finset.prod_pow]
    have hterm : ∀ p ∈ b₁.factorization.support,
        (p ^ (b₁.factorization p / u₂)) ^ u₂ = p ^ (b₁.factorization p) := by
      intro p _
      rw [← pow_mul, Nat.div_mul_cancel (hdvd p)]
    rw [Finset.prod_congr rfl hterm]
    exact Nat.factorization_prod_pow_eq_self (by have := hb₁.1; omega)
  have ha2 : 2 ≤ a := by
    by_contra h
    have h01 : a = 0 ∨ a = 1 := by omega
    rcases h01 with ha0 | ha1
    · rw [ha0, zero_pow (by omega : u₂ ≠ 0)] at hapow
      have := hb₁.1; omega
    · rw [ha1, one_pow] at hapow
      have := hb₁.1; omega
  by_contra hne
  have hu₂2 : 2 ≤ u₂ := by omega
  exact hb₁.2 a u₂ ha2 hu₂2 hapow

private lemma unique_primBase_pow {b₁ b₂ k₁ k₂ : ℕ}
    (hb₁ : IsPrimitiveBase b₁) (hb₂ : IsPrimitiveBase b₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (heq : b₁ ^ k₁ = b₂ ^ k₂) :
    b₁ = b₂ ∧ k₁ = k₂ := by
  have hu₂ : k₂ / Nat.gcd k₁ k₂ = 1 := coprime_exp_eq_one hb₁ hk₁ hk₂ heq
  have hu₁ : k₁ / Nat.gcd k₂ k₁ = 1 := coprime_exp_eq_one hb₂ hk₂ hk₁ heq.symm
  have hk : k₁ = k₂ := by
    have h1 : Nat.gcd k₂ k₁ * (k₁ / Nat.gcd k₂ k₁) = k₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right k₂ k₁)
    have h2 : Nat.gcd k₁ k₂ * (k₂ / Nat.gcd k₁ k₂) = k₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ k₂)
    rw [hu₁, mul_one] at h1
    rw [hu₂, mul_one] at h2
    rw [Nat.gcd_comm] at h1
    omega
  subst hk
  have hb : b₁ = b₂ := Nat.pow_left_injective (by omega : k₁ ≠ 0) heq
  exact ⟨hb, rfl⟩

private noncomputable def primBase (d : ℕ) : ℕ :=
  if h : 2 ≤ d then (exists_primBase_pow d h).choose else 0

private noncomputable def primExp (d : ℕ) : ℕ :=
  if h : 2 ≤ d then (exists_primBase_pow d h).choose_spec.choose else 0

private lemma primBase_spec {d : ℕ} (hd : 2 ≤ d) :
    IsPrimitiveBase (primBase d) ∧ 1 ≤ primExp d ∧ (primBase d) ^ (primExp d) = d := by
  simp only [primBase, primExp, dif_pos hd]
  exact (exists_primBase_pow d hd).choose_spec.choose_spec

private lemma primBase_pow_eq {b k : ℕ} (hb : IsPrimitiveBase b) (hk : 1 ≤ k) :
    primBase (b ^ k) = b ∧ primExp (b ^ k) = k := by
  have hge : 2 ≤ b ^ k := by
    calc 2 ≤ b := hb.1
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ k := Nat.pow_le_pow_right (by have := hb.1; omega) hk
  have hsp := primBase_spec hge
  exact unique_primBase_pow hsp.1 hb hsp.2.1 hk hsp.2.2

private lemma multiset_prod_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).prod = ∏ i ∈ s, (f i).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.prod_add, Finset.prod_insert ha, ih]

private lemma multiset_prod_map_pow (b : ℕ) (M : Multiset ℕ) :
    (M.map (fun j => b ^ j)).prod = b ^ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add, ih]

private lemma multiset_filter_sum {ι α : Type*} (p : α → Prop) [DecidablePred p]
    (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.filter_add, Finset.sum_insert ha, ih]

private lemma multiset_mem_sum {ι α : Type*} {s : Finset ι} {f : ι → Multiset α} {x : α} :
    x ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add, ih]
    constructor
    · rintro (h | ⟨i, hi, hx⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hx⟩
    · rintro ⟨i, hi, hx⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl hx
      · exact Or.inr ⟨i, hi', hx⟩

private lemma multiset_sum_filter_eq_self {ι α : Type*} [DecidableEq ι]
    (s : Finset ι) (M : Multiset α) (g : α → ι) (hmem : ∀ x ∈ M, g x ∈ s) :
    ∑ i ∈ s, M.filter (fun x => g x = i) = M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : g a ∈ s := hmem a (Multiset.mem_cons_self a M)
    have hM : ∀ x ∈ M, g x ∈ s := fun x hx => hmem x (Multiset.mem_cons_of_mem hx)
    have hstep : ∀ i ∈ s, (a ::ₘ M).filter (fun x => g x = i) =
        (if g a = i then ({a} : Multiset α) else 0) + M.filter (fun x => g x = i) := by
      intro i _
      by_cases h : g a = i
      · simp [Multiset.filter_cons_of_pos, h]
      · simp [Multiset.filter_cons_of_neg, h]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq s (g a),
      if_pos ha, ih hM]
    rfl

private noncomputable def partsAt (m : ℕ) (s : Factorizations m) (b : Base m) : Multiset ℕ :=
  (s.val.filter (fun d => primBase d = b.val.val)).map primExp

private lemma partsAt_pos {m : ℕ} (s : Factorizations m) (b : Base m) :
    ∀ {j}, j ∈ partsAt m s b → 0 < j := by
  intro j hj
  simp only [partsAt, Multiset.mem_map, Multiset.mem_filter] at hj
  rcases hj with ⟨d, ⟨hd, _⟩, rfl⟩
  have h2 : 2 ≤ d := s.property.1 d hd
  have hsp := primBase_spec h2
  omega

private lemma partsAt_pow_prod {m : ℕ} (s : Factorizations m) (b : Base m) :
    b.val.val ^ (partsAt m s b).sum = (s.val.filter (fun d => primBase d = b.val.val)).prod := by
  rw [← multiset_prod_map_pow]
  unfold partsAt
  rw [Multiset.map_map]
  have hmap : (s.val.filter (fun d => primBase d = b.val.val)).map
      ((fun j => b.val.val ^ j) ∘ primExp) =
      (s.val.filter (fun d => primBase d = b.val.val)).map id := by
    refine Multiset.map_congr rfl ?_
    intro d hd
    rw [Multiset.mem_filter] at hd
    have h2 : 2 ≤ d := s.property.1 d hd.1
    have hsp := primBase_spec h2
    simp only [Function.comp_apply, id, ← hd.2]
    exact hsp.2.2
  rw [hmap, Multiset.map_id]

private lemma sum_filter_factorizations {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) :
    ∑ b : Base m, s.val.filter (fun d => primBase d = b.val.val) = s.val := by
  have hbase : ∀ d ∈ s.val, primBase d ∈ (Finset.univ : Finset (Base m)).image (fun b => b.val.val) := by
    intro d hd
    have h2 : 2 ≤ d := s.property.1 d hd
    have hsp := primBase_spec h2
    have hdvd : d ∣ m := by
      rw [← s.property.2]
      exact Multiset.dvd_prod hd
    have hdm : d ≤ m := Nat.le_of_dvd (by omega) hdvd
    have hbd : primBase d ≤ d := by
      calc primBase d = (primBase d) ^ 1 := (pow_one _).symm
        _ ≤ (primBase d) ^ (primExp d) := Nat.pow_le_pow_right (by have := hsp.1.1; omega) hsp.2.1
        _ = d := hsp.2.2
    have hblt : primBase d < m + 1 := by omega
    refine Finset.mem_image.mpr ⟨⟨⟨primBase d, hblt⟩, hsp.1⟩, Finset.mem_univ _, rfl⟩
  have h1 := multiset_sum_filter_eq_self ((Finset.univ : Finset (Base m)).image (fun b => b.val.val))
    s.val primBase hbase
  rw [Finset.sum_image] at h1
  · exact h1
  · intro b₁ _ b₂ _ heq
    exact Subtype.ext (Fin.ext heq)

private lemma prod_partsAt_pow {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) :
    ∏ b : Base m, b.val.val ^ (partsAt m s b).sum = m := by
  calc ∏ b : Base m, b.val.val ^ (partsAt m s b).sum
      = ∏ b : Base m, (s.val.filter (fun d => primBase d = b.val.val)).prod := by
        refine Finset.prod_congr rfl fun b _ => partsAt_pow_prod s b
    _ = (∑ b : Base m, s.val.filter (fun d => primBase d = b.val.val)).prod :=
        (multiset_prod_sum _ _).symm
    _ = s.val.prod := by rw [sum_filter_factorizations hm s]
    _ = m := s.property.2

private lemma partsAt_sum_lt {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) (b : Base m) :
    (partsAt m s b).sum < m + 1 := by
  have hdvd : b.val.val ^ (partsAt m s b).sum ∣ m := by
    rcases Finset.dvd_prod_of_mem (fun b' : Base m => b'.val.val ^ (partsAt m s b').sum)
        (Finset.mem_univ b) with ⟨c, hc⟩
    exact ⟨c, by linarith [prod_partsAt_pow hm s]⟩
  have hle : b.val.val ^ (partsAt m s b).sum ≤ m := Nat.le_of_dvd (by omega) hdvd
  have h2le : 2 ^ (partsAt m s b).sum ≤ b.val.val ^ (partsAt m s b).sum :=
    Nat.pow_le_pow_left b.property.1 _
  have hlt : (partsAt m s b).sum < 2 ^ (partsAt m s b).sum := Nat.lt_two_pow_self
  omega

private noncomputable def fwdProfile (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) : Profiles m :=
  ⟨fun b => ⟨(partsAt m s b).sum, partsAt_sum_lt hm s b⟩, prod_partsAt_pow hm s⟩

private noncomputable def fwdPart (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) (b : Base m) :
    Nat.Partition ((fwdProfile m hm s).val b).val :=
  { parts := partsAt m s b
    parts_pos := by intro j hj; exact partsAt_pos s b hj
    parts_sum := rfl }

private noncomputable def fwd (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) :
    Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val :=
  ⟨fwdProfile m hm s, fwdPart m hm s⟩

private noncomputable def invMultiset (m : ℕ) (e : Profiles m)
    (P : ∀ b : Base m, Nat.Partition (e.val b).val) : Multiset ℕ :=
  ∑ b : Base m, (P b).parts.map (fun j => b.val.val ^ j)

private noncomputable def inv (m : ℕ)
    (x : Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) : Factorizations m := by
  refine ⟨invMultiset m x.1 x.2, ?_, ?_⟩
  · intro d hd
    rw [invMultiset, multiset_mem_sum] at hd
    rcases hd with ⟨b, _, hdb⟩
    rw [Multiset.mem_map] at hdb
    rcases hdb with ⟨j, hj, rfl⟩
    have hjpos : 0 < j := (x.2 b).parts_pos hj
    calc 2 ≤ b.val.val := b.property.1
      _ = b.val.val ^ 1 := (pow_one _).symm
      _ ≤ b.val.val ^ j := Nat.pow_le_pow_right (by have := b.property.1; omega) hjpos
  · rw [invMultiset, multiset_prod_sum]
    calc ∏ b : Base m, ((x.2 b).parts.map (fun j => b.val.val ^ j)).prod
        = ∏ b : Base m, b.val.val ^ (x.2 b).parts.sum := by
          refine Finset.prod_congr rfl fun b _ => multiset_prod_map_pow b.val.val (x.2 b).parts
      _ = ∏ b : Base m, b.val.val ^ (x.1.val b).val := by
          refine Finset.prod_congr rfl fun b _ => by rw [(x.2 b).parts_sum]
      _ = m := x.1.property

private lemma inv_fwd (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) :
    inv m (fwd m hm s) = s := by
  apply Subtype.ext
  change ∑ b : Base m, ((s.val.filter (fun d => primBase d = b.val.val)).map primExp).map
      (fun j => b.val.val ^ j) = s.val
  have hterm : ∀ b ∈ (Finset.univ : Finset (Base m)),
      ((s.val.filter (fun d => primBase d = b.val.val)).map primExp).map (fun j => b.val.val ^ j) =
      s.val.filter (fun d => primBase d = b.val.val) := by
    intro b _
    rw [Multiset.map_map]
    have hcongr : (s.val.filter (fun d => primBase d = b.val.val)).map
        ((fun j => b.val.val ^ j) ∘ primExp) =
        (s.val.filter (fun d => primBase d = b.val.val)).map id := by
      refine Multiset.map_congr rfl ?_
      intro d hd
      rw [Multiset.mem_filter] at hd
      have hsp := primBase_spec (s.property.1 d hd.1)
      simp only [Function.comp_apply, id, ← hd.2]
      exact hsp.2.2
    rw [hcongr, Multiset.map_id]
  rw [Finset.sum_congr rfl hterm]
  exact sum_filter_factorizations hm s

private lemma partsAt_inv (m : ℕ) (e : Profiles m)
    (P : ∀ b : Base m, Nat.Partition (e.val b).val) (b₀ : Base m) :
    partsAt m (inv m ⟨e, P⟩) b₀ = (P b₀).parts := by
  unfold partsAt
  change ((∑ b : Base m, (P b).parts.map (fun j => b.val.val ^ j)).filter
      (fun d => primBase d = b₀.val.val)).map primExp = (P b₀).parts
  rw [multiset_filter_sum]
  have hterm : ∀ b ∈ (Finset.univ : Finset (Base m)),
      ((P b).parts.map (fun j => b.val.val ^ j)).filter (fun d => primBase d = b₀.val.val) =
      if b = b₀ then (P b).parts.map (fun j => b.val.val ^ j) else 0 := by
    intro b _
    by_cases hbb : b = b₀
    · subst hbb
      rw [if_pos rfl, Multiset.filter_eq_self]
      intro d hd
      rw [Multiset.mem_map] at hd
      rcases hd with ⟨j, hj, rfl⟩
      exact (primBase_pow_eq b.property ((P b).parts_pos hj)).1
    · rw [if_neg hbb, Multiset.filter_eq_nil]
      intro d hd
      rw [Multiset.mem_map] at hd
      rcases hd with ⟨j, hj, rfl⟩
      rw [(primBase_pow_eq b.property ((P b).parts_pos hj)).1]
      intro hval
      exact hbb (Subtype.ext (Fin.ext hval))
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ b₀, if_pos (Finset.mem_univ b₀)]
  rw [Multiset.map_map]
  have hcongr : (P b₀).parts.map (primExp ∘ (fun j => b₀.val.val ^ j)) = (P b₀).parts.map id := by
    refine Multiset.map_congr rfl ?_
    intro j hj
    exact (primBase_pow_eq b₀.property ((P b₀).parts_pos hj)).2
  rw [hcongr, Multiset.map_id]

private lemma sigma_part_ext {m : ℕ} {e₁ e₂ : Profiles m}
    {P₁ : ∀ b : Base m, Nat.Partition (e₁.val b).val}
    {P₂ : ∀ b : Base m, Nat.Partition (e₂.val b).val}
    (he : e₁ = e₂)
    (hP : ∀ b : Base m, (P₁ b).parts = (P₂ b).parts) :
    (⟨e₁, P₁⟩ : Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) = ⟨e₂, P₂⟩ := by
  subst he
  congr 1
  funext b
  cases h1 : P₁ b
  cases h2 : P₂ b
  have hb := hP b
  rw [h1, h2] at hb
  simpa using hb

private lemma fwd_inv (m : ℕ) (hm : 1 ≤ m)
    (x : Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) :
    fwd m hm (inv m x) = x := by
  rcases x with ⟨e, P⟩
  have he : fwdProfile m hm (inv m ⟨e, P⟩) = e := by
    apply Subtype.ext
    funext b
    apply Fin.ext
    change (partsAt m (inv m ⟨e, P⟩) b).sum = (e.val b).val
    rw [partsAt_inv m e P b, (P b).parts_sum]
  exact sigma_part_ext he (fun b => partsAt_inv m e P b)

private noncomputable def equivFact (m : ℕ) (hm : 1 ≤ m) :
    Factorizations m ≃ (Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) where
  toFun := fwd m hm
  invFun := inv m
  left_inv := inv_fwd m hm
  right_inv := fwd_inv m hm

theorem main_proof : ∀ (m : ℕ), 1 ≤ m →
    Nat.card (Factorizations m) =
      ∑ e : Profiles m, ∏ b : Base m, Fintype.card (Nat.Partition (e.val b).val) := by
  intro m hm
  rw [Nat.card_congr (equivFact m hm), Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.card_pi]

end Mo459063

theorem OMA.solution : type_of% @OMA.S_mo_459063.main :=
  Mo459063.main_proof
