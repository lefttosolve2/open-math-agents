import OMAStatements.S_mo_459063
import Mathlib

open OMA.S_mo_459063

namespace OMA.S_mo_459063

open scoped Classical

theorem hv_exists (d : ℕ) (hd : 2 ≤ d) : ∃ b j : ℕ, IsPrimitiveBase b ∧ 1 ≤ j ∧ b ^ j = d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hp : IsPrimitiveBase d
    · exact ⟨d, 1, hp, le_refl _, pow_one d⟩
    · have hp' : ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ a ^ k = d := by
        by_contra hne
        apply hp
        refine ⟨hd, fun a k ha hk hak => hne ⟨a, k, ha, hk, hak⟩⟩
      obtain ⟨a, k, ha, hk, hak⟩ := hp'
      have hlt : a < d := by
        rw [← hak]
        calc a = a ^ 1 := (pow_one a).symm
          _ < a ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨b, j, hb, hj, hbj⟩ := ih a hlt ha
      exact ⟨b, j * k, hb, Nat.one_le_iff_ne_zero.2 (by positivity), by rw [pow_mul, hbj, hak]⟩

theorem hv_exp_one (b t r : ℕ) (hb : IsPrimitiveBase b) (h : b = t ^ r) : r = 1 := by
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · rcases Nat.lt_or_ge r 1 with h1 | h1
    · have : r = 0 := by omega
      rw [this, pow_zero] at h
      have := hb.1
      omega
    · omega
  · exfalso
    have ht : 2 ≤ t := by
      by_contra ht
      have ht' : t = 0 ∨ t = 1 := by omega
      rcases ht' with ht' | ht'
      · rw [ht', zero_pow (by omega)] at h; have := hb.1; omega
      · rw [ht', one_pow] at h; have := hb.1; omega
    exact hb.2 t r ht h2 h.symm

theorem hv_unique (b c j k : ℕ) (hb : IsPrimitiveBase b) (hc : IsPrimitiveBase c) (hj : 1 ≤ j)
    (_hk : 1 ≤ k) (h : b ^ j = c ^ k) : b = c ∧ j = k := by
  obtain ⟨t, ht1, ht2⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega)) h
  have e1 := hv_exp_one b t _ hb ht1
  have e2 := hv_exp_one c t _ hc ht2
  rw [e1, pow_one] at ht1
  rw [e2, pow_one] at ht2
  refine ⟨ht1.trans ht2.symm, ?_⟩
  have d1 := Nat.div_mul_cancel (Nat.gcd_dvd_left j k)
  have d2 := Nat.div_mul_cancel (Nat.gcd_dvd_right j k)
  rw [e2] at d1
  rw [e1] at d2
  omega

noncomputable def hvB (d : ℕ) : ℕ := if h : 2 ≤ d then Classical.choose (hv_exists d h) else 0

noncomputable def hvE (d : ℕ) : ℕ :=
  if h : 2 ≤ d then Classical.choose (Classical.choose_spec (hv_exists d h)) else 0

theorem hv_spec (d : ℕ) (h : 2 ≤ d) : IsPrimitiveBase (hvB d) ∧ 1 ≤ hvE d ∧ hvB d ^ hvE d = d := by
  unfold hvB hvE
  rw [dif_pos h, dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (hv_exists d h))

theorem hv_two_le_pow (b j : ℕ) (hb : IsPrimitiveBase b) (hj : 1 ≤ j) : 2 ≤ b ^ j :=
  le_trans hb.1 (Nat.le_self_pow (by omega) b)

theorem hv_of_pow (b j : ℕ) (hb : IsPrimitiveBase b) (hj : 1 ≤ j) :
    hvB (b ^ j) = b ∧ hvE (b ^ j) = j := by
  obtain ⟨h1, h2, h3⟩ := hv_spec (b ^ j) (hv_two_le_pow b j hb hj)
  exact hv_unique _ _ _ _ h1 hb h2 hj h3

theorem hv_prod_map_pow (b : ℕ) (S : Multiset ℕ) : (S.map (fun j => b ^ j)).prod = b ^ S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih, pow_add]

theorem hv_filter_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) (p : ℕ → Prop)
    [DecidablePred p] : (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

/-- The tuples of exponent multisets. -/
def T (m : ℕ) := {l : Base m → Multiset ℕ //
  (∀ b, ∀ j ∈ l b, 1 ≤ j) ∧ (∀ b, (l b).sum ≤ m) ∧ ∏ b : Base m, b.val.val ^ (l b).sum = m}

theorem hv_base_ne {m : ℕ} (b b' : Base m) (h : b' ≠ b) : b'.val.val ≠ b.val.val := by
  intro h'
  exact h (Subtype.ext (Fin.ext h'))

theorem hv_sum_filter (m : ℕ) (s : Multiset ℕ)
    (hs : ∀ d ∈ s, ∃ b : Base m, hvB d = b.val.val) :
    ∑ b : Base m, s.filter (fun d => hvB d = b.val.val) = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨b0, hb0⟩ := hs a (Multiset.mem_cons_self a s)
    have ih' := ih (fun d hd => hs d (Multiset.mem_cons_of_mem hd))
    simp only [Multiset.filter_cons, Finset.sum_add_distrib, ih']
    have : ∀ b : Base m, (hvB a = b.val.val) ↔ b0 = b := by
      intro b
      constructor
      · intro h; apply Subtype.ext; apply Fin.ext; rw [← hb0, h]
      · intro h; rw [← h, hb0]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, Multiset.singleton_add]

noncomputable def hvPhi (m : ℕ) (l : T m) : Factorizations m :=
  ⟨∑ b : Base m, (l.val b).map (fun j => b.val.val ^ j), by
    constructor
    · intro d hd
      rw [Multiset.mem_sum] at hd
      obtain ⟨b, -, hb⟩ := hd
      rw [Multiset.mem_map] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      exact hv_two_le_pow _ _ b.2 (l.2.1 b j hj)
    · rw [Multiset.prod_sum]
      simp only [hv_prod_map_pow]
      exact l.2.2.2⟩

theorem hv_mem_le (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) (d : ℕ) (hd : d ∈ s.val) : d ≤ m := by
  have h1 : d ∣ s.val.prod := Multiset.dvd_prod hd
  rw [s.2.2] at h1
  exact Nat.le_of_dvd (by omega) h1

theorem hv_base_mem (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) (d : ℕ) (hd : d ∈ s.val) :
    ∃ b : Base m, hvB d = b.val.val := by
  have h2 := s.2.1 d hd
  obtain ⟨hp, he, hpow⟩ := hv_spec d h2
  have hle : hvB d ≤ d := by
    calc hvB d ≤ hvB d ^ hvE d := Nat.le_self_pow (by omega) _
      _ = d := hpow
  have hlt : hvB d < m + 1 := by have := hv_mem_le m hm s d hd; omega
  exact ⟨⟨⟨hvB d, hlt⟩, hp⟩, rfl⟩

theorem hv_filter_prod (m : ℕ) (s : Factorizations m) (b : Base m) :
    b.val.val ^ ((s.val.filter (fun d => hvB d = b.val.val)).map hvE).sum =
      (s.val.filter (fun d => hvB d = b.val.val)).prod := by
  rw [← hv_prod_map_pow, Multiset.map_map]
  congr 1
  conv_rhs => rw [← Multiset.map_id (s.val.filter (fun d => hvB d = b.val.val))]
  apply Multiset.map_congr rfl
  intro d hd
  rw [Multiset.mem_filter] at hd
  obtain ⟨hd1, hd2⟩ := hd
  simp only [Function.comp, id]
  rw [← hd2]
  exact (hv_spec d (s.2.1 d hd1)).2.2

noncomputable def hvPsi (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) : T m :=
  ⟨fun b => (s.val.filter (fun d => hvB d = b.val.val)).map hvE, by
    refine ⟨?_, ?_, ?_⟩
    · intro b j hj
      rw [Multiset.mem_map] at hj
      obtain ⟨d, hd, rfl⟩ := hj
      rw [Multiset.mem_filter] at hd
      exact (hv_spec d (s.2.1 d hd.1)).2.1
    · intro b
      have hb2 : 2 ≤ b.val.val := b.2.1
      have h1 := hv_filter_prod m s b
      have h2 : (s.val.filter (fun d => hvB d = b.val.val)).prod ∣ m := by
        have := Multiset.prod_dvd_prod_of_le (Multiset.filter_le (fun d => hvB d = b.val.val) s.val)
        rw [s.2.2] at this
        exact this
      rw [← h1] at h2
      have h3 := Nat.le_of_dvd (by omega) h2
      have h4 := Nat.lt_pow_self (n := ((s.val.filter (fun d => hvB d = b.val.val)).map hvE).sum)
        (show 1 < b.val.val by omega)
      beta_reduce
      omega
    · simp only [hv_filter_prod]
      rw [← Multiset.prod_sum, hv_sum_filter m s.val (hv_base_mem m hm s)]
      exact s.2.2⟩

noncomputable def hvEquiv (m : ℕ) (hm : 1 ≤ m) : T m ≃ Factorizations m where
  toFun := hvPhi m
  invFun := hvPsi m hm
  left_inv := by
    intro l
    apply Subtype.ext
    funext b
    simp only [hvPsi, hvPhi]
    rw [hv_filter_sum]
    rw [Finset.sum_eq_single b]
    · rw [Multiset.filter_eq_self.2, Multiset.map_map]
      · conv_rhs => rw [← Multiset.map_id (l.val b)]
        apply Multiset.map_congr rfl
        intro j hj
        exact (hv_of_pow _ _ b.2 (l.2.1 b j hj)).2
      · intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        exact (hv_of_pow _ _ b.2 (l.2.1 b j hj)).1
    · intro b' _ hb'
      rw [Multiset.filter_eq_nil]
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [(hv_of_pow _ _ b'.2 (l.2.1 b' j hj)).1]
      exact hv_base_ne b b' hb'
    · intro h; exact absurd (Finset.mem_univ b) h
  right_inv := by
    intro s
    apply Subtype.ext
    simp only [hvPsi, hvPhi]
    conv_rhs => rw [← hv_sum_filter m s.val (hv_base_mem m hm s)]
    apply Finset.sum_congr rfl
    intro b _
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (s.val.filter (fun d => hvB d = b.val.val))]
    apply Multiset.map_congr rfl
    intro d hd
    rw [Multiset.mem_filter] at hd
    simp only [Function.comp, id]
    rw [← hd.2]
    exact (hv_spec d (s.2.1 d hd.1)).2.2

theorem hv_sigma_ext (m : ℕ) (e e' : Profiles m) (h : e' = e)
    (P' : ∀ b, Nat.Partition (e'.val b).val) (P : ∀ b, Nat.Partition (e.val b).val)
    (H : ∀ b, (P' b).parts = (P b).parts) :
    (⟨e', P'⟩ : Σ e : Profiles m, ∀ b, Nat.Partition (e.val b).val) = ⟨e, P⟩ := by
  subst h
  congr 1
  funext b
  exact Nat.Partition.ext (H b)

noncomputable def hvEquiv2 (m : ℕ) : T m ≃ Σ e : Profiles m, ∀ b, Nat.Partition (e.val b).val where
  toFun l := ⟨⟨fun b => ⟨(l.val b).sum, by have := l.2.2.1 b; omega⟩, l.2.2.2⟩,
    fun b => ⟨l.val b, fun hi => l.2.1 b _ hi, rfl⟩⟩
  invFun x := ⟨fun b => (x.2 b).parts, by
    refine ⟨fun b j hj => (x.2 b).parts_pos hj, fun b => ?_, ?_⟩
    · rw [(x.2 b).parts_sum]; have := (x.1.val b).2; omega
    · simp only [Nat.Partition.parts_sum]; exact x.1.2⟩
  left_inv l := rfl
  right_inv x := by
    obtain ⟨e, P⟩ := x
    apply hv_sigma_ext
    · apply Subtype.ext; funext b; apply Fin.ext; exact (P b).parts_sum
    · intro b; rfl

end OMA.S_mo_459063

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  intro m hm
  rw [← Nat.card_congr (OMA.S_mo_459063.hvEquiv m hm), Nat.card_congr (OMA.S_mo_459063.hvEquiv2 m),
    Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro e _
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro b _
  exact Nat.card_eq_fintype_card
