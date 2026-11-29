import OMAReductions.R_Erdos153_erdos_153_R1

-- Credit: @Oceanswave
/-! Powers-of-2 Sidon existence, exact sumset cardinality `|A + A| = n * (n + 1) / 2`, and
`iInf`-elimination bridge (`Erdos153.erdos_153.R1.H1`). -/

open scoped Pointwise Classical
open Filter Finset Nat

private lemma pow2_add_ordered_eq {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hlt_absurd : ∀ {x y z w : ℕ}, x ≤ y → z ≤ w → x < z → 2 ^ x + 2 ^ y ≠ 2 ^ z + 2 ^ w := by
    intro x y z w hxy hzw hxz h
    by_cases hxy_eq : x = y
    · subst hxy_eq
      have h1 : 2 ^ (x + 1) ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hxz
      have h2 : 2 ^ (x + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (hxz.trans_le hzw)
      have h3 : 2 ^ x + 2 ^ x = 2 ^ (x + 1) := by rw [pow_succ]; omega
      have hpos : 0 < 2 ^ (x + 1) := by positivity
      omega
    · have hxy_lt : x < y := lt_of_le_of_ne hxy hxy_eq
      have hfacL : 2 ^ x + 2 ^ y = 2 ^ x * (1 + 2 ^ (y - x)) := by
        rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hxy]
      have hfacR : 2 ^ z + 2 ^ w = 2 ^ x * (2 ^ (z - x) + 2 ^ (w - x)) := by
        rw [mul_add, ← pow_add, ← pow_add, Nat.add_sub_of_le hxz.le,
          Nat.add_sub_of_le (hxz.le.trans hzw)]
      rw [hfacL, hfacR] at h
      have hcancel : 1 + 2 ^ (y - x) = 2 ^ (z - x) + 2 ^ (w - x) :=
        Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ x) h
      have hev1 : 2 ∣ 2 ^ (y - x) := dvd_pow_self 2 (by omega)
      have hev2 : 2 ∣ 2 ^ (z - x) := dvd_pow_self 2 (by omega)
      have hev3 : 2 ∣ 2 ^ (w - x) := dvd_pow_self 2 (by omega)
      rcases hev1 with ⟨k1, hk1⟩
      rcases hev2 with ⟨k2, hk2⟩
      rcases hev3 with ⟨k3, hk3⟩
      omega
  have hac : a = c := by
    rcases lt_trichotomy a c with hlt | he | hgt
    · exact (hlt_absurd hab hcd hlt heq).elim
    · exact he
    · exact (hlt_absurd hcd hab hgt heq.symm).elim
  subst hac
  have hbd_pow : 2 ^ b = 2 ^ d := by omega
  have hbd : b = d := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hbd_pow
  exact ⟨rfl, hbd⟩

private lemma exists_sidon_of_card (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ IsSidon (A : Set ℕ) := by
  refine ⟨(Finset.range n).image (fun k => 2 ^ k), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num : 2 ≤ 2)),
      Finset.card_range]
  · unfold IsSidon
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a, _, rfl⟩ := hi₁
    obtain ⟨c, _, rfl⟩ := hj₁
    obtain ⟨b, _, rfl⟩ := hi₂
    obtain ⟨d, _, rfl⟩ := hj₂
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · obtain ⟨rfl, rfl⟩ := pow2_add_ordered_eq hab hcd heq
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := pow2_add_ordered_eq hab hdc (by linarith)
      exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := pow2_add_ordered_eq hba hcd (by linarith)
      exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := pow2_add_ordered_eq hba hdc (by linarith)
      exact Or.inl ⟨rfl, rfl⟩

private lemma sidon_add_card {A : Finset ℕ} (hS : IsSidon (A : Set ℕ)) :
    (A + A).card = A.card * (A.card + 1) / 2 := by
  let f : Sym2 ℕ → ℕ := Sym2.lift ⟨(· + ·), add_comm⟩
  have himg : A.sym2.image f = A + A := by
    ext x
    rw [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_sym2_iff] at hq
        exact ⟨a, hq a (Sym2.mem_mk_left a b), b, hq b (Sym2.mem_mk_right a b), rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨s(a, b), ?_, rfl⟩
      rw [Finset.mem_sym2_iff]
      intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
  have hinj : Set.InjOn f (A.sym2 : Set (Sym2 ℕ)) := by
    intro q1 hq1 q2 hq2 heq
    induction q1 using Sym2.ind with
    | _ a b =>
      induction q2 using Sym2.ind with
      | _ c d =>
        rw [Finset.mem_coe, Finset.mem_sym2_iff] at hq1 hq2
        have ha : a ∈ (A : Set ℕ) := hq1 a (Sym2.mem_mk_left a b)
        have hb : b ∈ (A : Set ℕ) := hq1 b (Sym2.mem_mk_right a b)
        have hc : c ∈ (A : Set ℕ) := hq2 c (Sym2.mem_mk_left c d)
        have hd : d ∈ (A : Set ℕ) := hq2 d (Sym2.mem_mk_right c d)
        have hsum : a + b = c + d := heq
        rcases hS a ha c hc b hb d hd hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_sym2, Nat.choose_two_right]
  simp [Nat.mul_comm]

private lemma sum_Ico_eq_sum_fin (S : Finset ℕ) :
    (∑ i : Set.Ico 1 S.card,
      ((S.orderIsoOfFin rfl ⟨i, i.2.2⟩ : ℕ) -
       (S.orderIsoOfFin rfl ⟨i - 1, by grind⟩ : ℕ)) ^ 2 : ℝ) =
    ((∑ j : Fin (S.card - 1),
      ((S.orderIsoOfFin rfl ⟨j.1 + 1, by omega⟩ : ℕ) -
       (S.orderIsoOfFin rfl ⟨j.1, by omega⟩ : ℕ)) ^ 2 : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  let e : Set.Ico 1 S.card ≃ Fin (S.card - 1) :=
    { toFun := fun i => ⟨i.1 - 1, by have := i.2.1; have := i.2.2; omega⟩
      invFun := fun j => ⟨j.1 + 1, by omega, by omega⟩
      left_inv := fun i => by ext; dsimp only; have := i.2.1; omega
      right_inv := fun j => by ext; dsimp only; omega }
  refine Finset.sum_equiv e (by simp) fun i _ => ?_
  have hi1 : 1 ≤ (i : ℕ) := i.2.1
  have hsub_add : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
  have h1 : (⟨(e i).1 + 1, by omega⟩ : Fin S.card) = ⟨i.1, i.2.2⟩ := by
    ext; exact hsub_add
  have h2 : (⟨(e i).1, by omega⟩ : Fin S.card) = ⟨i.1 - 1, by grind⟩ := by
    ext; rfl
  rw [h1, h2]
  have hle : (S.orderIsoOfFin rfl ⟨i.1 - 1, by grind⟩ : ℕ) ≤ (S.orderIsoOfFin rfl ⟨i.1, i.2.2⟩ : ℕ) :=
    (S.orderIsoOfFin rfl).monotone (show (⟨i.1 - 1, by grind⟩ : Fin S.card) ≤ ⟨i.1, i.2.2⟩ by
      show (i : ℕ) - 1 ≤ (i : ℕ); omega)
  push_cast [Nat.cast_sub hle]
  rfl

theorem OMA.solution : OMA.R_Erdos153_erdos_153_R1.H1 := by
  intro h2
  rw [tendsto_atTop_atTop]
  intro B
  set M : ℕ := max 1 ⌈B⌉₊
  obtain ⟨N0, hN0⟩ := h2 M
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hnN0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hne : Nonempty {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)} := by
    obtain ⟨A, hA⟩ := exists_sidon_of_card n
    exact ⟨⟨A, hA⟩⟩
  unfold Erdos153.f
  refine le_ciInf fun ⟨A, hAcard, hAsid⟩ => ?_
  have hAA_card : (A + A).card = n * (n + 1) / 2 := by
    rw [sidon_add_card hAsid, hAcard]
  have hAA_pos : 0 < (A + A).card := by
    rw [hAA_card]
    have : 2 ≤ n * (n + 1) := by nlinarith
    omega
  have hAA_rpos : (0 : ℝ) < ((A + A).card : ℝ) := by exact_mod_cast hAA_pos
  have hbound_nat := hN0 n hnN0 A hAcard hAsid
  have hsum_eq := sum_Ico_eq_sum_fin (A + A)
  dsimp only
  rw [hsum_eq, le_div_iff₀ hAA_rpos]
  have hBM : B ≤ (M : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 _)
  calc B * ((A + A).card : ℝ)
      ≤ (M : ℝ) * ((A + A).card : ℝ) := mul_le_mul_of_nonneg_right hBM hAA_rpos.le
    _ = ((M * (n * (n + 1) / 2) : ℕ) : ℝ) := by rw [hAA_card]; push_cast; rfl
    _ ≤ ((∑ j : Fin ((A + A).card - 1),
          (((A + A).orderIsoOfFin rfl ⟨j.1 + 1, by omega⟩ : ℕ) -
           ((A + A).orderIsoOfFin rfl ⟨j.1, by omega⟩ : ℕ)) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hbound_nat
