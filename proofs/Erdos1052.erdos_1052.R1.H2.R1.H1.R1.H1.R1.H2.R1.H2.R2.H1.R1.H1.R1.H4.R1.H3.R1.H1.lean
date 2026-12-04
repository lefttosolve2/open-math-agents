import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H3_R1

theorem L1 : ∀ (T : Finset ℕ) (f : ℕ → ℕ) (m : ℕ), (∀ x ∈ T, m ≤ f x) → (∏ x ∈ T, (f x + 1)) * m ^ T.card ≤ (∏ x ∈ T, f x) * (m + 1) ^ T.card := by
  intro T f m
  refine Finset.induction_on T ?_ ?_
  · intro _
    simp
  · intro a s ha ih h
    have hc : (insert a s).card = s.card + 1 := by
      rw [Finset.card_insert_eq_ite, if_neg ha]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hc, pow_succ, pow_succ]
    have h1 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have ham : m ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : (f a + 1) * m ≤ f a * (m + 1) := by nlinarith
    have h3 := Nat.mul_le_mul h1 h2
    calc (f a + 1) * (∏ x ∈ s, (f x + 1)) * (m ^ s.card * m)
        = ((∏ x ∈ s, (f x + 1)) * m ^ s.card) * ((f a + 1) * m) := by ring
      _ ≤ ((∏ x ∈ s, f x) * (m + 1) ^ s.card) * (f a * (m + 1)) := h3
      _ = f a * (∏ x ∈ s, f x) * ((m + 1) ^ s.card * (m + 1)) := by ring

theorem L2 : ∀ (c m : ℕ), 1 ≤ m → m * (m + 1) ^ c ≤ m ^ (c + 1) + 4 ^ c * m ^ c := by
  intro c m hm
  induction c with
  | zero => simp
  | succ c ih =>
    have hB : 1 ≤ 4 ^ c := Nat.one_le_pow c 4 (by norm_num)
    have e1 : m * (m + 1) ^ (c + 1) = (m + 1) * (m * (m + 1) ^ c) := by ring
    have e2 : m ^ (c + 1 + 1) = m ^ c * m * m := by ring
    have e3 : m ^ (c + 1) = m ^ c * m := by ring
    have e4 : (4:ℕ) ^ (c + 1) = 4 ^ c * 4 := by ring
    rw [e1, e2, e4, e3]
    rw [e3] at ih
    generalize m ^ c = A at ih ⊢
    generalize (4:ℕ) ^ c = B at ih hB ⊢
    generalize m * (m + 1) ^ c = X at ih ⊢
    have h1 : A * m ≤ B * (A * m) := by
      first
        | exact Nat.le_mul_of_pos_left _ hB
        | nlinarith [Nat.zero_le (A * m)]
    have h2 : B * A ≤ B * A * m := by
      first
        | exact Nat.le_mul_of_pos_right _ hm
        | nlinarith [Nat.zero_le (B * A)]
    have h3 : (m + 1) * X ≤ (m + 1) * (A * m + B * A) := Nat.mul_le_mul_left _ ih
    nlinarith [h1, h2, h3]

theorem L3 : ∀ (c m num den : ℕ), 1 ≤ m → den < num → num * m ^ c ≤ den * (m + 1) ^ c → m ≤ den * 4 ^ c := by
  intro c m num den hm hlt h
  have h2 := L2 c m hm
  have hpos : 0 < m ^ c := by positivity
  by_contra hc
  push_neg at hc
  have hc' : den * 4 ^ c * m ^ c < m * m ^ c := Nat.mul_lt_mul_of_pos_right hc hpos
  have h3 : m * (num * m ^ c) ≤ m * (den * (m + 1) ^ c) := Nat.mul_le_mul_left m h
  have h4 : den * (m * (m + 1) ^ c) ≤ den * (m ^ (c + 1) + 4 ^ c * m ^ c) :=
    Nat.mul_le_mul_left den h2
  have h5 : (den + 1) * (m * m ^ c) ≤ num * (m * m ^ c) :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hlt) le_rfl
  rw [pow_succ] at h4
  nlinarith [h3, h4, h5, hc']

theorem L4 : ∀ (T : Finset ℕ) (f : ℕ → ℕ) (num den x0 : ℕ), x0 ∈ T → (∀ x ∈ T, f x0 ≤ f x) → 1 ≤ f x0 → den < num → num * ∏ x ∈ T, f x = den * ∏ x ∈ T, (f x + 1) → f x0 ≤ den * 4 ^ T.card := by
  intro T f num den x0 _hx0 hmin hm hlt heq
  have hP : 0 < ∏ x ∈ T, f x :=
    Finset.prod_pos (fun x hx => lt_of_lt_of_le hm (hmin x hx))
  have h1 := L1 T f (f x0) hmin
  have h2 : (num * (f x0) ^ T.card) * ∏ x ∈ T, f x
      ≤ (den * (f x0 + 1) ^ T.card) * ∏ x ∈ T, f x := by
    calc (num * (f x0) ^ T.card) * ∏ x ∈ T, f x
        = (num * ∏ x ∈ T, f x) * (f x0) ^ T.card := by ring
      _ = den * ((∏ x ∈ T, (f x + 1)) * (f x0) ^ T.card) := by rw [heq]; ring
      _ ≤ den * ((∏ x ∈ T, f x) * (f x0 + 1) ^ T.card) := Nat.mul_le_mul_left den h1
      _ = (den * (f x0 + 1) ^ T.card) * ∏ x ∈ T, f x := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 hP
  exact L3 T.card (f x0) num den hm hlt h3

theorem L5 : ∀ (t num den : ℕ), 0 < den → ∃ B : ℕ, ∀ (T : Finset ℕ) (f : ℕ → ℕ), T.card ≤ t → (∀ x ∈ T, 1 ≤ f x) → num * ∏ x ∈ T, f x = den * ∏ x ∈ T, (f x + 1) → ∀ x ∈ T, f x ≤ B := by
  intro t
  induction t with
  | zero =>
    intro num den _
    refine ⟨0, ?_⟩
    intro T f hc _ _ x hx
    have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    subst hT
    simp at hx
  | succ t ih =>
    intro num den hden
    choose g hg using fun m : ℕ => ih (num * m) (den * (m + 1)) (Nat.mul_pos hden (Nat.succ_pos m))
    refine ⟨den * 4 ^ (t + 1) + ∑ m ∈ Finset.range (den * 4 ^ (t + 1) + 1), g m, ?_⟩
    intro T f hc hpos heq x hx
    have hne : T.Nonempty := ⟨x, hx⟩
    have hprodpos : 0 < ∏ y ∈ T, f y :=
      Finset.prod_pos (fun y hy => by have := hpos y hy; omega)
    by_cases hnd : num ≤ den
    · exfalso
      have hlt : ∏ y ∈ T, f y < ∏ y ∈ T, (f y + 1) :=
        Finset.prod_lt_prod_of_nonempty (fun y hy => by have := hpos y hy; omega)
          (fun y _ => Nat.lt_succ_self _) hne
      generalize ∏ y ∈ T, f y = P at *
      generalize ∏ y ∈ T, (f y + 1) = Q at *
      nlinarith
    · push_neg at hnd
      obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image T f hne
      have hb := L4 T f num den x0 hx0 hmin (hpos x0 hx0) hnd heq
      have hM : f x0 ≤ den * 4 ^ (t + 1) :=
        hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hc))
      have hT' : (T.erase x0).card ≤ t := by
        rw [Finset.card_erase_of_mem hx0]; omega
      have e1 : f x0 * ∏ y ∈ T.erase x0, f y = ∏ y ∈ T, f y :=
        Finset.mul_prod_erase T f hx0
      have e2 : (f x0 + 1) * ∏ y ∈ T.erase x0, (f y + 1) = ∏ y ∈ T, (f y + 1) :=
        Finset.mul_prod_erase T (fun y => f y + 1) hx0
      have heq' : num * f x0 * ∏ y ∈ T.erase x0, f y
          = den * (f x0 + 1) * ∏ y ∈ T.erase x0, (f y + 1) := by
        calc num * f x0 * ∏ y ∈ T.erase x0, f y
            = num * (f x0 * ∏ y ∈ T.erase x0, f y) := by ring
          _ = num * ∏ y ∈ T, f y := by rw [e1]
          _ = den * ∏ y ∈ T, (f y + 1) := heq
          _ = den * ((f x0 + 1) * ∏ y ∈ T.erase x0, (f y + 1)) := by rw [e2]
          _ = den * (f x0 + 1) * ∏ y ∈ T.erase x0, (f y + 1) := by ring
      by_cases hxx : x = x0
      · subst hxx
        omega
      · have hx' : x ∈ T.erase x0 := Finset.mem_erase.mpr ⟨hxx, hx⟩
        have h1 := hg (f x0) (T.erase x0) f hT'
          (fun y hy => hpos y (Finset.mem_of_mem_erase hy)) heq' x hx'
        have h2 : g (f x0) ≤ ∑ m ∈ Finset.range (den * 4 ^ (t + 1) + 1), g m :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (g i))
            (Finset.mem_range.mpr (by omega))
        omega

theorem L6 : ∀ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 3) → (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) = 2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p) → (S.filter (fun p => p % 3 ≠ 1)).card ≤ 8 := by
  intro a S hS heq
  set A := S.filter (fun p => p % 3 ≠ 1) with hA
  have h3 : ∀ p ∈ A, 3 ∣ p + 1 := by
    intro p hp
    rw [hA, Finset.mem_filter] at hp
    obtain ⟨hpr, hp3⟩ := hS p hp.1
    have h0 : p % 3 ≠ 0 := by
      intro h
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hd).symm
    have h1 := hp.2
    omega
  have h1 : (∏ _p ∈ A, (3:ℕ)) ∣ ∏ p ∈ A, (p+1) := by
    apply Finset.prod_dvd_prod_of_dvd
    exact h3
  rw [Finset.prod_const] at h1
  have h2 : (∏ p ∈ A, (p+1)) ∣ ∏ p ∈ S, (p+1) := by
    apply Finset.prod_dvd_prod_of_subset
    exact Finset.filter_subset _ _
  have hdvd : 3 ^ A.card ∣ ∏ p ∈ S, (p+1) := h1.trans h2
  have hdvd2 : 3 ^ A.card ∣ 3^8 * (2^(a+1) * 43 * ∏ p ∈ S, p) := by
    have h4 : 3 ^ A.card ∣ (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) :=
      Dvd.dvd.mul_left hdvd _
    rw [heq] at h4
    have e : 2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p)
        = 3^8 * (2^(a+1) * 43 * ∏ p ∈ S, p) := by ring
    rwa [e] at h4
  have hc : Nat.Coprime (3 ^ A.card) (2^(a+1) * 43 * ∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      first | norm_num | rfl | decide
    · first | norm_num | rfl | decide
    · apply Nat.Coprime.prod_right
      intro p hp
      obtain ⟨hpr, hp3⟩ := hS p hp
      exact (Nat.coprime_primes Nat.prime_three hpr).mpr (Ne.symm hp3)
  have h38 : 3 ^ A.card ∣ 3^8 := hc.dvd_of_dvd_mul_right hdvd2
  first
    | exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h38
    | exact (Nat.pow_dvd_pow_iff_le_right' (b := 1)).mp h38

theorem L7_aux1 (r a X : ℕ) (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3) (h43 : r ≠ 43)
    (h : r ∣ 2^(a+1) * (3^8*43) * X) : r ∣ X := by
  rcases (Nat.Prime.dvd_mul hr).mp h with h1 | h1
  · exfalso
    rcases (Nat.Prime.dvd_mul hr).mp h1 with h4 | h4
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (Nat.Prime.dvd_of_dvd_pow hr h4))
    · rcases (Nat.Prime.dvd_mul hr).mp h4 with h5 | h5
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (Nat.Prime.dvd_of_dvd_pow hr h5))
      · exact h43 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h5)
  · exact h1

theorem L7_aux2 (r : ℕ) (T : Finset ℕ) (hr : r.Prime) (hT : ∀ p ∈ T, p.Prime)
    (h : r ∣ ∏ p ∈ T, p) : r ∈ T := by
  obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finset_prod_iff hr.prime _).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hT p hp)).mp hrp]

theorem L7 : ∀ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 3) → (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) = 2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p) → (S.filter (fun p => p % 3 = 1 ∧ ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2)).card ≤ (S.filter (fun p => p % 3 ≠ 1)).card := by
  intro a S hS heq
  apply Finset.card_le_card_of_forall_subsingleton (fun p r => r ≠ 2 ∧ r ∣ p + 1)
  · intro p hp
    obtain ⟨hpS, -, r, hrmem, hr2, hr3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.mp hrmem
    have h1 : r ∣ (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) :=
      dvd_trans hrd (dvd_trans (Finset.dvd_prod_of_mem (fun x => x + 1) hpS) (dvd_mul_left _ _))
    rw [heq] at h1
    have h3 : r ≠ 3 := by omega
    have h43 : r ≠ 43 := by omega
    have hrS : r ∈ S :=
      L7_aux2 r S hrp (fun q hq => (hS q hq).1) (L7_aux1 r a _ hrp hr2 h3 h43 h1)
    exact ⟨r, Finset.mem_filter.mpr ⟨hrS, by omega⟩, hr2, hrd⟩
  · intro r hr p hp p' hp'
    obtain ⟨hp1, hr2, hpd⟩ := hp
    obtain ⟨hp1', -, hpd'⟩ := hp'
    obtain ⟨hrS, hr3⟩ := Finset.mem_filter.mp hr
    have hpS : p ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).1
    have hpS' : p' ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1')).1
    obtain ⟨hrp, hr3'⟩ := hS r hrS
    have h43 : r ≠ 43 := by omega
    by_contra hne
    have hsub : ({p, p'} : Finset ℕ) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨hpS, Finset.singleton_subset_iff.mpr hpS'⟩
    have hpair : r * r ∣ ∏ x ∈ ({p, p'} : Finset ℕ), (x + 1) := by
      rw [Finset.prod_pair hne]
      exact mul_dvd_mul hpd hpd'
    have hall : r * r ∣ (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) :=
      dvd_trans hpair (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (dvd_mul_left _ _))
    have hsplit : ∏ x ∈ S, x = r * ∏ x ∈ S.erase r, x :=
      (Finset.mul_prod_erase S (fun x => x) hrS).symm
    rw [heq, hsplit] at hall
    have hall2 : r * r ∣ r * (2^(a+1) * (3^8*43) * ∏ x ∈ S.erase r, x) := by
      have e : 2^(a+1) * (3^8*43) * (r * ∏ x ∈ S.erase r, x)
          = r * (2^(a+1) * (3^8*43) * ∏ x ∈ S.erase r, x) := by ring
      rw [← e]
      exact hall
    have hdiv := (mul_dvd_mul_iff_left hrp.ne_zero).mp hall2
    have hmem := L7_aux2 r (S.erase r) hrp
      (fun q hq => (hS q (Finset.mem_of_mem_erase hq)).1) (L7_aux1 r a _ hrp hr2 hr3' h43 hdiv)
    exact (Finset.mem_erase.mp hmem).1 rfl

theorem L8_aux {S : Finset ℕ} {P1 P2 P3 : ℕ → Prop} {i1 : DecidablePred P1}
    {i2 : DecidablePred P2} {i3 : DecidablePred P3} {k : ℕ}
    (h1 : (S.filter P1).card ≤ 8) (h2 : (S.filter P2).card ≤ (S.filter P1).card)
    (h3 : (S.filter P3).card ≤ k) (hcov : ∀ p ∈ S, P1 p ∨ P2 p ∨ P3 p) :
    S.card ≤ k + 16 := by
  have hsub : S ⊆ S.filter P1 ∪ S.filter P2 ∪ S.filter P3 := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hcov p hp with h | h | h
    · exact Or.inl (Or.inl ⟨hp, h⟩)
    · exact Or.inl (Or.inr ⟨hp, h⟩)
    · exact Or.inr ⟨hp, h⟩
  have h4 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

theorem L8 : ∀ (k a : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 3) → (S.filter (fun p => p % 3 = 1 ∧ ¬(∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2))).card ≤ k → (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) = 2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p) → S.card ≤ k + 16 := by
  intro k a S hS hC hE
  have h6 := L6 a S hS hE
  have h7 := L7 a S hS hE
  refine L8_aux h6 h7 hC ?_
  intro p _
  show p % 3 ≠ 1 ∨ (p % 3 = 1 ∧ ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2) ∨
    (p % 3 = 1 ∧ ¬(∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2))
  by_cases h1 : p % 3 = 1
  · by_cases h2 : ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inl h1

theorem L9 : ∀ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 3) → (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) = 2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p) → 564246 * ∏ x ∈ insert 0 S, (if x = 0 then 2^a else x) = 524288 * ∏ x ∈ insert 0 S, ((if x = 0 then 2^a else x) + 1) := by
  intro a S h heq
  have h0 : (0:ℕ) ∉ S := fun hm => Nat.not_prime_zero (h 0 hm).1
  have e1 : ∏ x ∈ S, (if x = 0 then 2^a else x) = ∏ x ∈ S, x :=
    Finset.prod_congr rfl (fun x hx => if_neg (Nat.Prime.ne_zero (h x hx).1))
  have e2 : ∏ x ∈ S, ((if x = 0 then 2^a else x) + 1) = ∏ x ∈ S, (x + 1) :=
    Finset.prod_congr rfl (fun x hx => by rw [if_neg (Nat.Prime.ne_zero (h x hx).1)])
  rw [Finset.prod_insert h0, Finset.prod_insert h0, e1, e2, if_pos rfl]
  calc 564246 * (2^a * ∏ x ∈ S, x)
      = 2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p) := by ring
    _ = (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) := heq.symm
    _ = 524288 * ((2^a + 1) * ∏ x ∈ S, (x + 1)) := by ring

theorem L10 : ∀ k : ℕ, ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 3) → (S.filter (fun p => p % 3 = 1 ∧ ¬(∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2))).card ≤ k → (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) = 2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p) → 2^a ≤ B ∧ ∀ p ∈ S, p ≤ B := by
  intro k
  obtain ⟨B, hB⟩ := L5 (k+17) 564246 524288 (by norm_num)
  refine ⟨B, fun a S hS hk heq => ?_⟩
  have hc := L8 k a S hS hk heq
  have hcard : (insert 0 S).card ≤ k + 17 :=
    (Finset.card_insert_le 0 S).trans (by omega)
  have key := hB (insert 0 S) (fun x => if x = 0 then 2^a else x) hcard
    (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · show 1 ≤ (if (0:ℕ) = 0 then 2^a else 0)
        rw [if_pos rfl]
        exact Nat.one_le_two_pow
      · show 1 ≤ (if x = 0 then 2^a else x)
        rw [if_neg (hS x hx).1.ne_zero]
        exact (hS x hx).1.one_lt.le)
    (L9 a S hS heq)
  constructor
  · have h : (if (0:ℕ) = 0 then 2^a else 0) ≤ B := key 0 (Finset.mem_insert_self 0 S)
    rwa [if_pos rfl] at h
  · intro p hp
    have h : (if p = 0 then 2^a else p) ≤ B := key p (Finset.mem_insert_of_mem hp)
    rwa [if_neg (hS p hp).1.ne_zero] at h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  exact L10
