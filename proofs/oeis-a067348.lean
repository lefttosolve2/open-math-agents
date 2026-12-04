import OMAStatements.S_oeis_a067348
import Mathlib

namespace OMA.P_oeis_a067348

private lemma div_mod_unique {p q r : ℕ} (hr : r < p) :
    (p * q + r) / p = q ∧ (p * q + r) % p = r := by
  have hp : 0 < p := by omega
  have hdiv := Nat.div_add_mod (p * q + r) p
  have hlt := Nat.mod_lt (p * q + r) hp
  have hq : (p * q + r) / p = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hltq | hgtq
    · have : (p * q + r) / p + 1 ≤ q := hltq
      nlinarith
    · have : q + 1 ≤ (p * q + r) / p := hgtq
      nlinarith
  exact ⟨hq, by rw [hq] at hdiv; omega⟩

private lemma not_dvd_choose_double_step {p q r : ℕ} (hp : p.Prime)
    (hr : 2 * r < p) (hq : ¬ p ∣ Nat.choose (2 * q) q) :
    ¬ p ∣ Nat.choose (2 * (p * q + r)) (p * q + r) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 := div_mod_unique (p := p) (q := 2 * q) (r := 2 * r) hr
  have h2 := div_mod_unique (p := p) (q := q) (r := r) (by omega)
  have heq : 2 * (p * q + r) = p * (2 * q) + 2 * r := by ring
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 2 * (p * q + r)) (k := p * q + r)
  rw [heq, h1.1, h1.2] at hluc
  rw [h2.1, h2.2] at hluc
  rw [← heq] at hluc
  intro hdvd
  have hmul : p ∣ Nat.choose (2 * r) r * Nat.choose (2 * q) q :=
    (hluc.dvd_iff dvd_rfl).1 hdvd
  rcases hp.dvd_mul.1 hmul with hd1 | hd2
  · have hfac : Nat.choose (2 * r) r ∣ (2 * r).factorial := by
      refine ⟨r.factorial * (2 * r - r).factorial, ?_⟩
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)]
    have hp_le : p ≤ 2 * r := (hp.dvd_factorial).1 (dvd_trans hd1 hfac)
    omega
  · exact hq hd2

private lemma not_isTerm_of_five_digits {p m d₄ d₃ d₂ d₁ : ℕ} (hp : p.Prime)
    (h4 : 2 * d₄ < p) (h3 : 2 * d₃ < p) (h2 : 2 * d₂ < p) (h1 : 2 * d₁ < p)
    (hm : m = p * (p * (p * (p * d₄ + d₃) + d₂) + d₁)) :
    ¬ OMA.S_oeis_a067348.IsTerm (2 * m) := by
  have h0 : ¬ p ∣ Nat.choose (2 * 0) 0 := by
    simp only [mul_zero, Nat.choose_zero_right]
    exact hp.not_dvd_one
  have hs4 : ¬ p ∣ Nat.choose (2 * (p * 0 + d₄)) (p * 0 + d₄) :=
    not_dvd_choose_double_step hp h4 h0
  simp only [mul_zero, zero_add] at hs4
  have hs3 := not_dvd_choose_double_step hp h3 hs4
  have hs2 := not_dvd_choose_double_step hp h2 hs3
  have hs1 := not_dvd_choose_double_step hp h1 hs2
  have hs0 := not_dvd_choose_double_step hp (by have := hp.pos; omega : 2 * 0 < p) hs1
  simp only [add_zero] at hs0
  rw [← hm] at hs0
  intro hterm
  have hdiv : 2 * m / 2 = m := by omega
  have hdvd_ch : 2 * m ∣ Nat.choose (2 * m) m := by
    have h := hterm.2
    rw [hdiv] at h
    exact h
  have hpm : p ∣ m := ⟨p * (p * (p * d₄ + d₃) + d₂) + d₁, hm⟩
  have hp2m : p ∣ 2 * m := dvd_mul_of_dvd_right hpm 2
  exact hs0 (dvd_trans hp2m hdvd_ch)

private lemma exists_three_step_lt_half {p x Δ : ℕ} (hlo : p ≤ 4 * Δ) (hhi : 4 * Δ ≤ 3 * p) :
    2 * (x % p) < p ∨ 2 * ((x + Δ) % p) < p ∨ 2 * ((x + 2 * Δ) % p) < p := by
  have hp_pos : 0 < p := by omega
  set y : ℕ := x % p
  have hy_lt : y < p := Nat.mod_lt x hp_pos
  have hm1 : (x + Δ) % p = (y + Δ) % p := by
    rw [Nat.add_mod, Nat.add_mod y Δ]; dsimp only [y]; rw [Nat.mod_mod]
  have hm2 : (x + 2 * Δ) % p = (y + 2 * Δ) % p := by
    rw [Nat.add_mod, Nat.add_mod y (2 * Δ)]; dsimp only [y]; rw [Nat.mod_mod]
  rw [hm1, hm2]
  by_cases hy : 2 * y < p
  · exact Or.inl hy
  · right
    by_cases hΔ : 2 * Δ < p
    · by_cases hsum : p ≤ y + Δ
      · left
        have heq : y + Δ = p * 1 + (y + Δ - p) := by omega
        have hmod : (y + Δ) % p = y + Δ - p := by
          rw [heq]
          exact (div_mod_unique (by omega)).2
        rw [hmod]
        omega
      · right
        have heq : y + 2 * Δ = p * 1 + (y + 2 * Δ - p) := by omega
        have hmod : (y + 2 * Δ) % p = y + 2 * Δ - p := by
          rw [heq]
          exact (div_mod_unique (by omega)).2
        rw [hmod]
        omega
    · have heq1 : y + Δ = p * 1 + (y + Δ - p) := by omega
      have hmod1 : (y + Δ) % p = y + Δ - p := by
        rw [heq1]
        exact (div_mod_unique (by omega)).2
      by_cases h1 : 2 * (y + Δ - p) < p
      · left
        rw [hmod1]
        exact h1
      · right
        have heq2 : y + 2 * Δ = p * 2 + (y + 2 * Δ - 2 * p) := by omega
        have hmod2 : (y + 2 * Δ) % p = y + 2 * Δ - 2 * p := by
          rw [heq2]
          exact (div_mod_unique (by omega)).2
        rw [hmod2]
        omega

private lemma exists_good_step {p H v : ℕ} (hp_pos : 0 < p) (hH : 1 ≤ H)
    (h1 : p ≤ 4 * H * (v % p)) (h2 : p ≤ 4 * H * (p - v % p)) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ H ∧ p ≤ 4 * ((h * v) % p) ∧ 4 * ((h * v) % p) ≤ 3 * p := by
  classical
  set r : ℕ := v % p
  have hr_lt : r < p := Nat.mod_lt v hp_pos
  have hmul_mod : ∀ h : ℕ, (h * v) % p = (h * r) % p := by
    intro h
    rw [Nat.mul_mod, Nat.mul_mod h r]; dsimp only [r]; rw [Nat.mod_mod]
  by_cases hmid : p ≤ 4 * r ∧ 4 * r ≤ 3 * p
  · refine ⟨1, le_rfl, hH, ?_, ?_⟩
    · rw [hmul_mod 1, one_mul, Nat.mod_eq_of_lt hr_lt]; exact hmid.1
    · rw [hmul_mod 1, one_mul, Nat.mod_eq_of_lt hr_lt]; exact hmid.2
  · by_cases hsmall : 4 * r < p
    · have hex : ∃ h : ℕ, 1 ≤ h ∧ p ≤ 4 * (h * r) := by
        refine ⟨H, hH, ?_⟩
        have : 4 * (H * r) = 4 * H * r := by ring
        omega
      let h : ℕ := Nat.find hex
      have hspec : 1 ≤ h ∧ p ≤ 4 * (h * r) := Nat.find_spec hex
      have hhH : h ≤ H := Nat.find_min' hex ⟨hH, by have : 4 * (H * r) = 4 * H * r := by ring; omega⟩
      have hgt1 : 1 < h := by
        by_contra hle
        have heq1 : h = 1 := by omega
        rw [heq1, one_mul] at hspec
        omega
      have hprev : 4 * ((h - 1) * r) < p := by
        by_contra hge
        push_neg at hge
        exact Nat.find_min hex (by omega : h - 1 < h) ⟨by omega, hge⟩
      have hstep : h * r = (h - 1) * r + r := by
        have : h = (h - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hltp : h * r < p := by omega
      refine ⟨h, hspec.1, hhH, ?_, ?_⟩
      · rw [hmul_mod h, Nat.mod_eq_of_lt hltp]; exact hspec.2
      · rw [hmul_mod h, Nat.mod_eq_of_lt hltp]; omega
    · have hlarge : 3 * p < 4 * r := by omega
      set r' : ℕ := p - r
      have hr'_small : 4 * r' < p := by omega
      have hex : ∃ h : ℕ, 1 ≤ h ∧ p ≤ 4 * (h * r') := by
        refine ⟨H, hH, ?_⟩
        have : 4 * (H * r') = 4 * H * r' := by ring
        omega
      let h : ℕ := Nat.find hex
      have hspec : 1 ≤ h ∧ p ≤ 4 * (h * r') := Nat.find_spec hex
      have hhH : h ≤ H := Nat.find_min' hex ⟨hH, by have : 4 * (H * r') = 4 * H * r' := by ring; omega⟩
      have hgt1 : 1 < h := by
        by_contra hle
        have heq1 : h = 1 := by omega
        rw [heq1, one_mul] at hspec
        omega
      have hprev : 4 * ((h - 1) * r') < p := by
        by_contra hge
        push_neg at hge
        exact Nat.find_min hex (by omega : h - 1 < h) ⟨by omega, hge⟩
      have hstep : h * r' = (h - 1) * r' + r' := by
        have : h = (h - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hhr'_pos : 0 < h * r' := by omega
      have hhr'_lt : h * r' < p := by omega
      have hsum : h * r + h * r' = h * p := by
        rw [← mul_add, show r + r' = p by omega]
      have hhr_eq : h * r = p * (h - 1) + (p - h * r') := by
        have hp_mul : h * p = p * (h - 1) + p := by
          have : h = (h - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul, mul_comm]
        omega
      have hmod : (h * r) % p = p - h * r' := by
        rw [hhr_eq]
        exact (div_mod_unique (by omega)).2
      refine ⟨h, hspec.1, hhH, ?_, ?_⟩
      · rw [hmul_mod h, hmod]; omega
      · rw [hmul_mod h, hmod]; omega

private lemma card_filter_mod_lt_half {p A x₀ v : ℕ} (hp_pos : 0 < p) (hA : 4 ≤ A)
    (h1 : p ≤ 4 * ((A - 1) / 3) * (v % p)) (h2 : p ≤ 4 * ((A - 1) / 3) * (p - v % p)) :
    A - 1 ≤ 9 * ((Finset.Ico 1 A).filter (fun a => 2 * ((x₀ + a * v) % p) < p)).card := by
  have hH : 1 ≤ (A - 1) / 3 := by omega
  obtain ⟨h, hh1, hhH, hlo, hhi⟩ := exists_good_step hp_pos hH h1 h2
  set Δ : ℕ := (h * v) % p
  let G : Finset ℕ := (Finset.Ico 1 A).filter (fun a => 2 * ((x₀ + a * v) % p) < p)
  have h3h : 3 * h ≤ A - 1 := by omega
  let B : ℕ := A - 1 - 2 * h
  have hsub : Finset.Ico 1 (B + 1) ⊆ (G ∪ G.image (· - h)) ∪ G.image (· - 2 * h) := by
    intro a ha
    simp only [Finset.mem_Ico] at ha
    have ha0 : a < A := by omega
    have ha1 : a + h < A := by omega
    have ha2 : a + 2 * h < A := by omega
    have hstep1 : (x₀ + (a + h) * v) % p = ((x₀ + a * v) + Δ) % p := by
      have heq : x₀ + (a + h) * v = (x₀ + a * v) + h * v := by ring
      rw [heq, Nat.add_mod, Nat.add_mod (x₀ + a * v) Δ]; dsimp only [Δ]; rw [Nat.mod_mod]
    have hstep2 : (x₀ + (a + 2 * h) * v) % p = ((x₀ + a * v) + 2 * Δ) % p := by
      have heq : x₀ + (a + 2 * h) * v = (x₀ + a * v) + 2 * (h * v) := by ring
      rw [heq, Nat.add_mod, Nat.add_mod (x₀ + a * v) (2 * Δ), Nat.mul_mod 2 (h * v),
        Nat.mul_mod 2 Δ]; dsimp only [Δ]; rw [Nat.mod_mod]
    rcases exists_three_step_lt_half (x := x₀ + a * v) hlo hhi with c0 | c1 | c2
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      simp only [G, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨ha.1, ha0⟩, c0⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨a + h, ?_, by omega⟩
      simp only [G, Finset.mem_filter, Finset.mem_Ico]
      rw [hstep1]
      exact ⟨⟨by omega, ha1⟩, c1⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨a + 2 * h, ?_, by omega⟩
      simp only [G, Finset.mem_filter, Finset.mem_Ico]
      rw [hstep2]
      exact ⟨⟨by omega, ha2⟩, c2⟩
  have hcard1 := Finset.card_le_card hsub
  have hcard2 := Finset.card_union_le (G ∪ G.image (· - h)) (G.image (· - 2 * h))
  have hcard3 := Finset.card_union_le G (G.image (· - h))
  have him1 : (G.image (· - h)).card ≤ G.card := Finset.card_image_le
  have him2 : (G.image (· - 2 * h)).card ≤ G.card := Finset.card_image_le
  have hico : (Finset.Ico 1 (B + 1)).card = B := by simp [Nat.card_Ico]
  rw [hico] at hcard1
  change A - 1 ≤ 9 * G.card
  omega

private lemma card_filter_prod_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (R : α → β → Prop)
    [DecidablePred (fun x : α × β => R x.1 x.2)] [∀ a, DecidablePred (R a)] :
    ((S ×ˢ T).filter (fun x => R x.1 x.2)).card = ∑ a ∈ S, (T.filter (R a)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : ((insert a s) ×ˢ T).filter (fun x => R x.1 x.2) =
        (({a} ×ˢ T).filter (fun x => R x.1 x.2)) ∪ ((s ×ˢ T).filter (fun x => R x.1 x.2)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton]
      tauto
    have hdisj : Disjoint (({a} ×ˢ T).filter (fun x => R x.1 x.2))
        ((s ×ˢ T).filter (fun x => R x.1 x.2)) := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx1 hx2
      exact ha (hx1.1.1 ▸ hx2.1.1)
    have hrow : (({a} ×ˢ T).filter (fun x => R x.1 x.2)).card = (T.filter (R a)).card := by
      apply le_antisymm
      · apply Finset.card_le_card_of_injOn (fun x : α × β => x.2)
        · intro ⟨x, y⟩ hxy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_singleton] at hxy ⊢
          exact ⟨hxy.1.2, hxy.1.1 ▸ hxy.2⟩
        · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_singleton] at h1 h2
          exact Prod.ext (h1.1.1.trans h2.1.1.symm) heq
      · apply Finset.card_le_card_of_injOn (fun y : β => (a, y))
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_singleton] at hy ⊢
          exact ⟨⟨rfl, hy.1⟩, hy.2⟩
        · intro y₁ _ y₂ _ heq
          exact congr_arg Prod.snd heq
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hrow, ih, Finset.sum_insert ha]

private lemma sum_filter_comm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [DecidablePred (fun x : α × β => R x.1 x.2)]
    [DecidablePred (fun x : β × α => R x.2 x.1)]
    [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (fun a => R a b)] :
    ∑ a ∈ A, (B.filter (R a)).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  rw [← card_filter_prod_eq_sum A B R, ← card_filter_prod_eq_sum B A (fun b a => R a b)]
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn Prod.swap
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.swap] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro x₁ _ x₂ _ h
      exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
  · apply Finset.card_le_card_of_injOn Prod.swap
    · intro ⟨b, a⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.swap] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro x₁ _ x₂ _ h
      exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)

private lemma prod_primes_dvd (S : Finset ℕ) (m : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∣ m) :
    (∏ p ∈ S, p) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := (hS p (Finset.mem_insert_self p s)).1
    have hp_dvd : p ∣ m := (hS p (Finset.mem_insert_self p s)).2
    have hs_dvd : (∏ q ∈ s, q) ∣ m := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime (∏ q ∈ s, q) p :=
      Nat.coprime_prod_left_iff.2 fun q hq => by
        have hne : q ≠ p := fun h => hp (h ▸ hq)
        exact (Nat.coprime_primes (hS q (Finset.mem_insert_of_mem hq)).1 hp_prime).2 hne
    rw [Finset.prod_insert hp]
    rcases hp_dvd with ⟨t, rfl⟩
    have ht : (∏ q ∈ s, q) ∣ t := (hcop.dvd_mul_left).1 hs_dvd
    rcases ht with ⟨u, rfl⟩
    exact ⟨u, by ring⟩

private lemma prime_exceptions_ge {p A N : ℕ} (hp : p.Prime) (hp1000 : 1000 < p)
    (hA30 : 30 ≤ A) (hAp : 100 * A ^ 2 < p) (hAN : 2 * A * p ^ 2 ≤ N)
    (hNA : N ≤ 4 * (A - 1) * p ^ 2) :
    N ≤ 108 * p * ((Finset.Icc 1 N).filter
      (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k) ∧
        p ∣ OMA.S_oeis_a067348.hex k)).card := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  let hp2 : ℕ := (p - 1) / 2
  have hhp2 : 2 * hp2 + 1 = p := by omega
  let H : ℕ := (A - 1) / 3
  have hH9 : 9 ≤ H := by omega
  have h40A : 40 * A < p := by nlinarith
  have h2bound : 2 * (2 * A ^ 2 + 4 * A + 3) < p := by nlinarith
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).1 (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hp_zero : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).2 dvd_rfl
  have zmod_eq_of_lt : ∀ x y : ℕ, x < p → y < p → (x : ZMod p) = (y : ZMod p) → x = y := by
    have hstep : ∀ x y : ℕ, x ≤ y → y < p → (x : ZMod p) = (y : ZMod p) → x = y := by
      intro x y hxy hyp heq
      have h0 : ((y - x : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hxy, heq, sub_self]
      have hdvd : p ∣ y - x := (ZMod.natCast_eq_zero_iff (y - x) p).1 h0
      by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    intro x y hxp hyp heq
    rcases le_total x y with h | h
    · exact hstep x y h hyp heq
    · exact (hstep y x h hxp heq.symm).symm
  have hinj_sq : Set.InjOn (fun c : ℕ => (2 * c ^ 2) % p) (Finset.Icc 1 hp2 : Set ℕ) := by
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
    have hz : ((2 * c₁ ^ 2 : ℕ) : ZMod p) = ((2 * c₂ ^ 2 : ℕ) : ZMod p) := by
      have h1 := Nat.div_add_mod (2 * c₁ ^ 2) p
      have h2 := Nat.div_add_mod (2 * c₂ ^ 2) p
      have hc1 := congr_arg (Nat.cast : ℕ → ZMod p) h1
      have hc2 := congr_arg (Nat.cast : ℕ → ZMod p) h2
      push_cast at hc1 hc2
      rw [hp_zero, zero_mul, zero_add] at hc1 hc2
      rw [← hc1, ← hc2, heq]
    push_cast at hz
    have hsq : (c₁ : ZMod p) ^ 2 = (c₂ : ZMod p) ^ 2 := mul_left_cancel₀ h2ne hz
    have hfac : ((c₁ : ZMod p) - (c₂ : ZMod p)) * ((c₁ : ZMod p) + (c₂ : ZMod p)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hfac with h | h
    · exact zmod_eq_of_lt c₁ c₂ (by omega) (by omega) (sub_eq_zero.1 h)
    · have hsum0 : ((c₁ + c₂ : ℕ) : ZMod p) = 0 := by push_cast; exact h
      have hdvd : p ∣ c₁ + c₂ := (ZMod.natCast_eq_zero_iff (c₁ + c₂) p).1 hsum0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hinj_four : Set.InjOn (fun c : ℕ => (4 * c) % p) (Finset.Icc 1 hp2 : Set ℕ) := by
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
    have hz : ((4 * c₁ : ℕ) : ZMod p) = ((4 * c₂ : ℕ) : ZMod p) := by
      have h1 := Nat.div_add_mod (4 * c₁) p
      have h2 := Nat.div_add_mod (4 * c₂) p
      have hc1 := congr_arg (Nat.cast : ℕ → ZMod p) h1
      have hc2 := congr_arg (Nat.cast : ℕ → ZMod p) h2
      push_cast at hc1 hc2
      rw [hp_zero, zero_mul, zero_add] at hc1 hc2
      rw [← hc1, ← hc2, heq]
    push_cast at hz
    exact zmod_eq_of_lt c₁ c₂ (by omega) (by omega) (mul_left_cancel₀ h4ne hz)
  let Bad₁ : Finset ℕ := (Finset.Icc 1 hp2).filter
    (fun c => (2 * c ^ 2) % p < A ∨ p - 1 - A < (2 * c ^ 2) % p)
  let Bad₂ : Finset ℕ := (Finset.Icc 1 hp2).filter
    (fun c => 4 * H * ((4 * c) % p) < p ∨ 4 * H * (p - (4 * c) % p) < p)
  let GoodC : Finset ℕ := (Finset.Icc 1 hp2).filter
    (fun c => A ≤ (2 * c ^ 2) % p ∧ (2 * c ^ 2) % p ≤ p - 1 - A ∧
      p ≤ 4 * H * ((4 * c) % p) ∧ p ≤ 4 * H * (p - (4 * c) % p))
  have hBad₁_le : Bad₁.card ≤ 2 * A := by
    have hmaps : Set.MapsTo (fun c : ℕ => (2 * c ^ 2) % p) (Bad₁ : Set ℕ)
        ((Finset.range A ∪ Finset.Ico (p - A) p : Finset ℕ) : Set ℕ) := by
      intro c hc
      simp only [Finset.mem_coe, Bad₁, Finset.mem_filter, Finset.mem_Icc] at hc
      have hlt : (2 * c ^ 2) % p < p := Nat.mod_lt _ hp.pos
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      rcases hc.2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hlt⟩
    have hinj' : Set.InjOn (fun c : ℕ => (2 * c ^ 2) % p) (Bad₁ : Set ℕ) :=
      hinj_sq.mono (Finset.filter_subset _ _)
    have hc1 := Finset.card_le_card_of_injOn _ hmaps hinj'
    have hc2 := Finset.card_union_le (Finset.range A) (Finset.Ico (p - A) p)
    simp only [Finset.card_range, Nat.card_Ico] at hc2
    omega
  have hBad₂_le : Bad₂.card ≤ 2 * (p / (4 * H) + 1) := by
    set B₂ : ℕ := p / (4 * H) + 1
    have h4H_pos : 0 < 4 * H := by omega
    have hmaps : Set.MapsTo (fun c : ℕ => (4 * c) % p) (Bad₂ : Set ℕ)
        ((Finset.range B₂ ∪ Finset.Ico (p - B₂) p : Finset ℕ) : Set ℕ) := by
      intro c hc
      simp only [Finset.mem_coe, Bad₂, Finset.mem_filter, Finset.mem_Icc] at hc
      have hlt : (4 * c) % p < p := Nat.mod_lt _ hp.pos
      have hdiv := Nat.div_add_mod p (4 * H)
      have hmod_lt := Nat.mod_lt p h4H_pos
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      rcases hc.2 with h | h
      · left
        have : (4 * c) % p ≤ p / (4 * H) := by nlinarith
        omega
      · right
        have : p - (4 * c) % p ≤ p / (4 * H) := by nlinarith
        omega
    have hinj' : Set.InjOn (fun c : ℕ => (4 * c) % p) (Bad₂ : Set ℕ) :=
      hinj_four.mono (Finset.filter_subset _ _)
    have hc1 := Finset.card_le_card_of_injOn _ hmaps hinj'
    have hc2 := Finset.card_union_le (Finset.range B₂) (Finset.Ico (p - B₂) p)
    simp only [Finset.card_range, Nat.card_Ico] at hc2
    omega
  have hGoodC_ge : p ≤ 3 * GoodC.card := by
    have hcov : Finset.Icc 1 hp2 ⊆ (GoodC ∪ Bad₁) ∪ Bad₂ := by
      intro c hc
      simp only [GoodC, Bad₁, Bad₂, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : (2 * c ^ 2) % p < A ∨ p - 1 - A < (2 * c ^ 2) % p
      · exact Or.inl (Or.inr ⟨hc, h1⟩)
      · by_cases h2 : 4 * H * ((4 * c) % p) < p ∨ 4 * H * (p - (4 * c) % p) < p
        · exact Or.inr ⟨hc, h2⟩
        · left; left
          refine ⟨hc, ?_, ?_, ?_, ?_⟩ <;> omega
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (GoodC ∪ Bad₁) Bad₂
    have h3 := Finset.card_union_le GoodC Bad₁
    have hicc : (Finset.Icc 1 hp2).card = hp2 := by simp [Nat.card_Icc]
    rw [hicc] at h1
    have hdiv_bound : 36 * (p / (4 * H)) ≤ p := by
      have hdiv := Nat.div_add_mod p (4 * H)
      have h36 : 36 ≤ 4 * H := by omega
      have : 36 * (p / (4 * H)) ≤ 4 * H * (p / (4 * H)) :=
        Nat.mul_le_mul_right (p / (4 * H)) h36
      omega
    omega
  let GoodC₁ : Finset ℕ := GoodC.filter (fun c => (2 * c ^ 2) % p ≤ hp2)
  let GoodC₂ : Finset ℕ := GoodC.filter (fun c => hp2 < (2 * c ^ 2) % p)
  have hGoodC_split : GoodC.card = GoodC₁.card + GoodC₂.card := by
    have hu : GoodC = GoodC₁ ∪ GoodC₂ := by
      ext c
      simp only [GoodC₁, GoodC₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hc
        rcases le_or_gt ((2 * c ^ 2) % p) hp2 with h | h
        · exact Or.inl ⟨hc, h⟩
        · exact Or.inr ⟨hc, h⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint GoodC₁ GoodC₂ := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [GoodC₁, GoodC₂, Finset.mem_filter] at h1 h2
      omega
    rw [hu, Finset.card_union_of_disjoint hd]
  let P₁ : ℕ → ℕ → Prop := fun c a =>
    2 * ((2 * a ^ 2 * p + (2 * c ^ 2) / p - 4 * a * c) % p) < p
  let P₂ : ℕ → ℕ → Prop := fun c a =>
    2 * (((2 * a ^ 2 + 2 * a) * p + (hp2 + 4 * a * c + 2 * c + (2 * c ^ 2) / p + 1)) % p) < p
  let Pairs₁ : Finset (ℕ × ℕ) := (GoodC₁ ×ˢ Finset.Ico 1 A).filter (fun ca => P₁ ca.1 ca.2)
  let Pairs₂ : Finset (ℕ × ℕ) := (GoodC₂ ×ˢ Finset.Ico 1 A).filter (fun ca => P₂ ca.1 ca.2)
  have hPairs₁_ge : GoodC₁.card * (A - 1) ≤ 9 * Pairs₁.card := by
    rw [card_filter_prod_eq_sum GoodC₁ (Finset.Ico 1 A) P₁, Finset.mul_sum]
    have hconst : GoodC₁.card * (A - 1) = ∑ _c ∈ GoodC₁, (A - 1) := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [hconst]
    apply Finset.sum_le_sum
    intro c hc
    simp only [GoodC₁, GoodC, Finset.mem_filter, Finset.mem_Icc] at hc
    set v₁ : ℕ := p - (4 * c) % p
    have hv₁_mod : v₁ % p = v₁ := by
      have h4c_pos : 0 < (4 * c) % p := by
        by_contra h0
        have heq0 : (4 * c) % p = 0 := by omega
        have h := hc.1.2.2.2.1
        rw [heq0, mul_zero] at h
        omega
      exact Nat.mod_eq_of_lt (by omega)
    have hfilt_eq : (Finset.Ico 1 A).filter (P₁ c) =
        (Finset.Ico 1 A).filter (fun a => 2 * (((2 * c ^ 2) / p + a * v₁) % p) < p) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ico, P₁]
      refine and_congr_right fun ha => ?_
      have h4ac_le : 4 * a * c ≤ 2 * a ^ 2 * p := by
        have hstep : 4 * c ≤ 2 * a * p := by nlinarith
        have hmul : a * (4 * c) ≤ a * (2 * a * p) := Nat.mul_le_mul_left a hstep
        have hL : 4 * a * c = a * (4 * c) := by ring
        have hR : 2 * a ^ 2 * p = a * (2 * a * p) := by ring
        omega
      have h4c_div := Nat.div_add_mod (4 * c) p
      have h4c_lt : (4 * c) % p < p := Nat.mod_lt _ hp.pos
      have hsum_eq : (2 * a ^ 2 * p + (2 * c ^ 2) / p - 4 * a * c) +
          p * (a * ((4 * c) / p)) + p * a =
          ((2 * c ^ 2) / p + a * v₁) + p * (2 * a ^ 2) := by
        have h1 : 4 * a * c = a * (4 * c) := by ring
        have h2 : a * (4 * c) = p * (a * ((4 * c) / p)) + a * ((4 * c) % p) := by
          calc
            a * (4 * c) = a * (p * ((4 * c) / p) + (4 * c) % p) := by rw [h4c_div]
            _ = p * (a * ((4 * c) / p)) + a * ((4 * c) % p) := by ring
        have h3 : a * v₁ + a * ((4 * c) % p) = p * a := by
          rw [← mul_add, show v₁ + (4 * c) % p = p by omega, mul_comm]
        omega
      have hmod_eq : (2 * a ^ 2 * p + (2 * c ^ 2) / p - 4 * a * c) % p =
          ((2 * c ^ 2) / p + a * v₁) % p := by
        have hL : ((2 * a ^ 2 * p + (2 * c ^ 2) / p - 4 * a * c) +
            p * (a * ((4 * c) / p) + a)) % p =
            (2 * a ^ 2 * p + (2 * c ^ 2) / p - 4 * a * c) % p := by
          rw [add_comm, Nat.mul_add_mod]
        have hR : (((2 * c ^ 2) / p + a * v₁) + p * (2 * a ^ 2)) % p =
            ((2 * c ^ 2) / p + a * v₁) % p := by
          rw [add_comm, Nat.mul_add_mod]
        have hsum' : (2 * a ^ 2 * p + (2 * c ^ 2) / p - 4 * a * c) +
            p * (a * ((4 * c) / p) + a) =
            ((2 * c ^ 2) / p + a * v₁) + p * (2 * a ^ 2) := by
          have : p * (a * ((4 * c) / p) + a) = p * (a * ((4 * c) / p)) + p * a := by ring
          omega
        rw [← hL, hsum', hR]
      rw [hmod_eq]
    rw [hfilt_eq]
    have h4c_lt : (4 * c) % p < p := Nat.mod_lt _ hp.pos
    have hp_sub : p - v₁ % p = (4 * c) % p := by rw [hv₁_mod]; omega
    exact card_filter_mod_lt_half hp.pos (by omega)
      (by rw [hv₁_mod]; exact hc.1.2.2.2.2)
      (by rw [hp_sub]; exact hc.1.2.2.2.1)
  have hPairs₂_ge : GoodC₂.card * (A - 1) ≤ 9 * Pairs₂.card := by
    rw [card_filter_prod_eq_sum GoodC₂ (Finset.Ico 1 A) P₂, Finset.mul_sum]
    have hconst : GoodC₂.card * (A - 1) = ∑ _c ∈ GoodC₂, (A - 1) := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [hconst]
    apply Finset.sum_le_sum
    intro c hc
    simp only [GoodC₂, GoodC, Finset.mem_filter, Finset.mem_Icc] at hc
    have hfilt_eq : (Finset.Ico 1 A).filter (P₂ c) =
        (Finset.Ico 1 A).filter
          (fun a => 2 * (((hp2 + 2 * c + (2 * c ^ 2) / p + 1) + a * (4 * c)) % p) < p) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ico, P₂]
      refine and_congr_right fun _ => ?_
      have heq : (2 * a ^ 2 + 2 * a) * p + (hp2 + 4 * a * c + 2 * c + (2 * c ^ 2) / p + 1) =
          p * (2 * a ^ 2 + 2 * a) + ((hp2 + 2 * c + (2 * c ^ 2) / p + 1) + a * (4 * c)) := by
        ring
      rw [heq, Nat.mul_add_mod]
    rw [hfilt_eq]
    exact card_filter_mod_lt_half hp.pos (by omega) hc.1.2.2.2.1 hc.1.2.2.2.2
  let E_p₁ : Finset ℕ := (Finset.Icc 1 N).filter
    (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k) ∧ p ∣ k)
  let E_p₂ : Finset ℕ := (Finset.Icc 1 N).filter
    (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k) ∧ p ∣ 2 * k - 1)
  have hCard₁ : Pairs₁.card ≤ E_p₁.card := by
    apply Finset.card_le_card_of_injOn (fun ca : ℕ × ℕ => p * (ca.2 * p - ca.1))
    · intro ⟨c, a⟩ hca
      simp only [Finset.mem_coe, Pairs₁, Finset.mem_filter, Finset.mem_product, GoodC₁, GoodC,
        Finset.mem_Icc, Finset.mem_Ico, P₁] at hca
      simp only [Finset.mem_coe, E_p₁, Finset.mem_filter, Finset.mem_Icc]
      rcases hca with ⟨⟨⟨⟨⟨hc1, hchp⟩, hA_le_r, _, _, _⟩, hr_le_hp⟩, ha1, haA⟩, hP1⟩
      set k : ℕ := p * (a * p - c)
      have hcap : c < a * p := by nlinarith
      have hk_ge : 1 ≤ k := by
        have : 1 ≤ a * p - c := by omega
        nlinarith
      have hk_le : k ≤ N := by
        have hk1 : k ≤ a * p ^ 2 := by
          have : a * p - c ≤ a * p := Nat.sub_le _ _
          calc
            k = p * (a * p - c) := rfl
            _ ≤ p * (a * p) := Nat.mul_le_mul_left p this
            _ = a * p ^ 2 := by ring
        have hk2 : a * p ^ 2 ≤ A * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) haA.le
        have hAN' : 2 * (A * p ^ 2) ≤ N := by
          have : 2 * (A * p ^ 2) = 2 * A * p ^ 2 := by ring
          omega
        omega
      refine ⟨⟨hk_ge, hk_le⟩, ?_, ⟨a * p - c, rfl⟩⟩
      set q : ℕ := (2 * c ^ 2) / p
      set r : ℕ := (2 * c ^ 2) % p
      have hqr : p * q + r = 2 * c ^ 2 := Nat.div_add_mod (2 * c ^ 2) p
      have hq_lt : q < p := by
        have : 2 * c ^ 2 < p * p := by nlinarith
        nlinarith
      set W₁ : ℕ := 2 * a ^ 2 * p + q - 4 * a * c
      have h4ac_le : 4 * a * c ≤ 2 * a ^ 2 * p := by
        have hstep : 4 * c ≤ 2 * a * p := by nlinarith
        have hmul : a * (4 * c) ≤ a * (2 * a * p) := Nat.mul_le_mul_left a hstep
        have hL : 4 * a * c = a * (4 * c) := by ring
        have hR : 2 * a ^ 2 * p = a * (2 * a * p) := by ring
        omega
      set d₄ : ℕ := W₁ / p
      set d₃ : ℕ := W₁ % p
      have hW1 : p * d₄ + d₃ = W₁ := Nat.div_add_mod W₁ p
      have hd4_bound : 2 * d₄ < p := by
        have hW1_le : W₁ ≤ (2 * A ^ 2 + 1) * p := by
          have ha2 : 2 * a ^ 2 ≤ 2 * A ^ 2 := by nlinarith
          have hmul : (2 * a ^ 2) * p ≤ (2 * A ^ 2) * p := Nat.mul_le_mul_right p ha2
          have hR : (2 * A ^ 2 + 1) * p = (2 * A ^ 2) * p + p := by ring
          omega
        have hd4_le : d₄ ≤ 2 * A ^ 2 + 1 := by
          by_contra hlt
          have h1 : (2 * A ^ 2 + 2) * p ≤ d₄ * p := Nat.mul_le_mul_right p (by omega)
          have h2 : p * d₄ = d₄ * p := mul_comm p d₄
          have h3 : (2 * A ^ 2 + 2) * p = (2 * A ^ 2 + 1) * p + p := by ring
          omega
        omega
      have hm_eq : OMA.S_oeis_a067348.hex k =
          p * (p * (p * (p * d₄ + d₃) + (r - a)) + c) := by
        unfold OMA.S_oeis_a067348.hex
        have h1 : 1 ≤ 2 * k := by omega
        have h2 : c ≤ a * p := hcap.le
        have h3 : a ≤ r := by omega
        have h4 : 4 * a * c ≤ 2 * a ^ 2 * p + q := by omega
        have hqr_z : (p : ℤ) * q + r = 2 * (c : ℤ) ^ 2 := by exact_mod_cast hqr
        have hW1_z : (p : ℤ) * d₄ + d₃ = W₁ := by exact_mod_cast hW1
        have hW1_def : (W₁ : ℤ) = 2 * (a : ℤ) ^ 2 * p + q - 4 * a * c := by
          dsimp only [W₁]; zify [h4]; ring
        have hk_z : (k : ℤ) = p * (a * p - c) := by
          dsimp only [k]; zify [h2]; ring
        zify [h1, h3]
        rw [hk_z]
        linear_combination -(p : ℤ) ^ 3 * (hW1_z + hW1_def) - (p : ℤ) ^ 2 * hqr_z
      exact not_isTerm_of_five_digits hp hd4_bound hP1 (by omega) (by omega) hm_eq
    · intro ⟨c₁, a₁⟩ h1 ⟨c₂, a₂⟩ h2 heq
      simp only [Finset.mem_coe, Pairs₁, Finset.mem_filter, Finset.mem_product, GoodC₁, GoodC,
        Finset.mem_Icc, Finset.mem_Ico] at h1 h2
      have hsub : a₁ * p - c₁ = a₂ * p - c₂ := by nlinarith
      have h1_lt : c₁ < p := by omega
      have h2_lt : c₂ < p := by omega
      have h1_le : c₁ ≤ a₁ * p := by nlinarith
      have h2_le : c₂ ≤ a₂ * p := by nlinarith
      have hq1 : a₁ * p - c₁ = p * (a₁ - 1) + (p - c₁) := by
        have : a₁ * p = p * (a₁ - 1) + p := by
          have ha : a₁ = (a₁ - 1) + 1 := by omega
          conv_lhs => rw [ha, add_mul, one_mul, mul_comm]
        omega
      have hq2 : a₂ * p - c₂ = p * (a₂ - 1) + (p - c₂) := by
        have : a₂ * p = p * (a₂ - 1) + p := by
          have ha : a₂ = (a₂ - 1) + 1 := by omega
          conv_lhs => rw [ha, add_mul, one_mul, mul_comm]
        omega
      have hd1 := div_mod_unique (p := p) (q := a₁ - 1) (r := p - c₁) (by omega)
      have hd2 := div_mod_unique (p := p) (q := a₂ - 1) (r := p - c₂) (by omega)
      have hdiv_eq : (a₁ * p - c₁) / p = (a₂ * p - c₂) / p := congr_arg (· / p) hsub
      have hmod_eq : (a₁ * p - c₁) % p = (a₂ * p - c₂) % p := congr_arg (· % p) hsub
      rw [hq1, hq2, hd1.1, hd2.1] at hdiv_eq
      rw [hq1, hq2, hd1.2, hd2.2] at hmod_eq
      exact Prod.ext (by omega) (by omega)
  have hCard₂ : Pairs₂.card ≤ E_p₂.card := by
    apply Finset.card_le_card_of_injOn (fun ca : ℕ × ℕ => (p * ((2 * ca.2 + 1) * p + 2 * ca.1) + 1) / 2)
    · intro ⟨c, a⟩ hca
      simp only [Finset.mem_coe, Pairs₂, Finset.mem_filter, Finset.mem_product, GoodC₂, GoodC,
        Finset.mem_Icc, Finset.mem_Ico, P₂] at hca
      simp only [Finset.mem_coe, E_p₂, Finset.mem_filter, Finset.mem_Icc]
      rcases hca with ⟨⟨⟨⟨⟨hc1, hchp⟩, _, hr_le_hi, _, _⟩, hr_gt_hp⟩, ha1, haA⟩, hP2⟩
      set u : ℕ := (2 * a + 1) * p + 2 * c
      have hu_odd : p * u + 1 = 2 * ((hp2 * u + a * p + c + hp2) + 1) := by
        dsimp only [u]
        rw [← hhp2]
        ring
      set k : ℕ := (p * u + 1) / 2
      have h2k : 2 * k = p * u + 1 := by omega
      have h2km1 : 2 * k - 1 = p * u := by omega
      have hk_ge : 1 ≤ k := by nlinarith
      have hk_le : k ≤ N := by
        have ha_le : 2 * a + 2 ≤ 2 * A := by omega
        have hu_le : u ≤ 2 * A * p := by dsimp only [u]; nlinarith
        have hpu1 : p * u ≤ p * (2 * A * p) := Nat.mul_le_mul_left p hu_le
        have hpu2 : p * (2 * A * p) = 2 * A * p ^ 2 := by ring
        omega
      refine ⟨⟨hk_ge, hk_le⟩, ?_, ⟨u, h2km1⟩⟩
      set q : ℕ := (2 * c ^ 2) / p
      set r : ℕ := (2 * c ^ 2) % p
      have hqr : p * q + r = 2 * c ^ 2 := Nat.div_add_mod (2 * c ^ 2) p
      have hq_lt : q < p := by
        have : 2 * c ^ 2 < p * p := by nlinarith
        nlinarith
      set W₂ : ℕ := (2 * a ^ 2 + 2 * a) * p + (hp2 + 4 * a * c + 2 * c + q + 1)
      set d₄ : ℕ := W₂ / p
      set d₃ : ℕ := W₂ % p
      have hW2 : p * d₄ + d₃ = W₂ := Nat.div_add_mod W₂ p
      have hd4_bound : 2 * d₄ < p := by
        have hW2_le : W₂ ≤ (2 * A ^ 2 + 4 * A + 3) * p := by
          have ha2 : 2 * a ^ 2 + 2 * a ≤ 2 * A ^ 2 + 2 * A := by nlinarith
          have hmul : (2 * a ^ 2 + 2 * a) * p ≤ (2 * A ^ 2 + 2 * A) * p :=
            Nat.mul_le_mul_right p ha2
          have h4ac : 4 * a * c ≤ 2 * A * p := by nlinarith
          have hR : (2 * A ^ 2 + 4 * A + 3) * p =
              (2 * A ^ 2 + 2 * A) * p + 2 * A * p + 3 * p := by ring
          omega
        have hd4_le : d₄ ≤ 2 * A ^ 2 + 4 * A + 3 := by
          by_contra hlt
          have h1 : (2 * A ^ 2 + 4 * A + 4) * p ≤ d₄ * p := Nat.mul_le_mul_right p (by omega)
          have h2 : p * d₄ = d₄ * p := mul_comm p d₄
          have h3 : (2 * A ^ 2 + 4 * A + 4) * p = (2 * A ^ 2 + 4 * A + 3) * p + p := by ring
          omega
        omega
      have hm_eq : OMA.S_oeis_a067348.hex k =
          p * (p * (p * (p * d₄ + d₃) + (r - hp2 + a)) + c) := by
        unfold OMA.S_oeis_a067348.hex
        have h2m : 2 * (k * (2 * k - 1)) = (p * u + 1) * (p * u) := by
          rw [← mul_assoc, h2k, h2km1]
        have hr_ge : hp2 ≤ r := by omega
        have h2eq : 2 * (k * (2 * k - 1)) =
            2 * (p * (p * (p * (p * d₄ + d₃) + (r - hp2 + a)) + c)) := by
          rw [h2m]
          have hqr_z : (p : ℤ) * q + r = 2 * (c : ℤ) ^ 2 := by exact_mod_cast hqr
          have hW2_z : (p : ℤ) * d₄ + d₃ = W₂ := by exact_mod_cast hW2
          have hW2_def : (W₂ : ℤ) =
              (2 * (a : ℤ) ^ 2 + 2 * a) * p + (hp2 + 4 * a * c + 2 * c + q + 1) := by
            dsimp only [W₂]; push_cast; ring
          have hp_z : (2 : ℤ) * hp2 + 1 = p := by exact_mod_cast hhp2
          have hu_z : (u : ℤ) = (2 * (a : ℤ) + 1) * p + 2 * c := by
            dsimp only [u]; push_cast; ring
          zify [hr_ge]
          rw [hu_z]
          linear_combination -2 * (p : ℤ) ^ 3 * (hW2_z + hW2_def) -
            2 * (p : ℤ) ^ 2 * hqr_z - (p : ℤ) ^ 2 * ((p : ℤ) - 1) * hp_z
        omega
      exact not_isTerm_of_five_digits hp hd4_bound hP2 (by omega) (by omega) hm_eq
    · intro ⟨c₁, a₁⟩ h1 ⟨c₂, a₂⟩ h2 heq
      simp only [Finset.mem_coe, Pairs₂, Finset.mem_filter, Finset.mem_product, GoodC₂, GoodC,
        Finset.mem_Icc, Finset.mem_Ico] at h1 h2
      set u₁ : ℕ := (2 * a₁ + 1) * p + 2 * c₁
      set u₂ : ℕ := (2 * a₂ + 1) * p + 2 * c₂
      have hu1_odd : p * u₁ + 1 = 2 * ((hp2 * u₁ + a₁ * p + c₁ + hp2) + 1) := by
        dsimp only [u₁]; rw [← hhp2]; ring
      have hu2_odd : p * u₂ + 1 = 2 * ((hp2 * u₂ + a₂ * p + c₂ + hp2) + 1) := by
        dsimp only [u₂]; rw [← hhp2]; ring
      have hpu_eq : p * u₁ = p * u₂ := by omega
      have hu_eq : u₁ = u₂ := by nlinarith
      have hd1 := div_mod_unique (p := p) (q := 2 * a₁ + 1) (r := 2 * c₁) (by omega)
      have hd2 := div_mod_unique (p := p) (q := 2 * a₂ + 1) (r := 2 * c₂) (by omega)
      have hu1' : u₁ = p * (2 * a₁ + 1) + 2 * c₁ := by dsimp only [u₁]; ring
      have hu2' : u₂ = p * (2 * a₂ + 1) + 2 * c₂ := by dsimp only [u₂]; ring
      have hdiv_eq : u₁ / p = u₂ / p := congr_arg (· / p) hu_eq
      have hmod_eq : u₁ % p = u₂ % p := congr_arg (· % p) hu_eq
      rw [hu1', hu2', hd1.1, hd2.1] at hdiv_eq
      rw [hu1', hu2', hd1.2, hd2.2] at hmod_eq
      exact Prod.ext (by omega) (by omega)
  let E_p : Finset ℕ := (Finset.Icc 1 N).filter
    (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k) ∧
      p ∣ OMA.S_oeis_a067348.hex k)
  have hsub_E : E_p₁ ∪ E_p₂ ⊆ E_p := by
    intro k hk
    simp only [E_p₁, E_p₂, E_p, Finset.mem_union, Finset.mem_filter] at hk ⊢
    rcases hk with ⟨hkI, hnt, hpk⟩ | ⟨hkI, hnt, hpk⟩
    · exact ⟨hkI, hnt, dvd_mul_of_dvd_left hpk (2 * k - 1)⟩
    · exact ⟨hkI, hnt, dvd_mul_of_dvd_right hpk k⟩
  have hdisj_E : Disjoint E_p₁ E_p₂ := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [E_p₁, E_p₂, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    rcases h1.2.2 with ⟨x, hx⟩
    rcases h2.2.2 with ⟨y, hy⟩
    have hxy : y < 2 * x := by nlinarith
    have hmul : p * (2 * x - y) = 1 := by
      have : p * (2 * x - y) + p * y = p * (2 * x) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hxy.le]
      omega
    have h1_le : 1 ≤ 2 * x - y := by omega
    nlinarith
  have hEp_ge : Pairs₁.card + Pairs₂.card ≤ E_p.card := by
    calc
      Pairs₁.card + Pairs₂.card ≤ E_p₁.card + E_p₂.card := Nat.add_le_add hCard₁ hCard₂
      _ = (E_p₁ ∪ E_p₂).card := (Finset.card_union_of_disjoint hdisj_E).symm
      _ ≤ E_p.card := Finset.card_le_card hsub_E
  have h9Ep : GoodC.card * (A - 1) ≤ 9 * E_p.card := by
    rw [hGoodC_split, add_mul]
    omega
  have h27Ep : p * (A - 1) ≤ 27 * E_p.card := by
    have hmul1 : p * (A - 1) ≤ (3 * GoodC.card) * (A - 1) :=
      Nat.mul_le_mul_right (A - 1) hGoodC_ge
    have hmul2 : 3 * (GoodC.card * (A - 1)) ≤ 3 * (9 * E_p.card) :=
      Nat.mul_le_mul_left 3 h9Ep
    have hL : (3 * GoodC.card) * (A - 1) = 3 * (GoodC.card * (A - 1)) := by ring
    omega
  have h108 : 4 * (A - 1) * p ^ 2 ≤ 108 * p * E_p.card := by
    have hmul := Nat.mul_le_mul_left (4 * p) h27Ep
    have hL : 4 * (A - 1) * p ^ 2 = (4 * p) * (p * (A - 1)) := by ring
    have hR : 108 * p * E_p.card = (4 * p) * (27 * E_p.card) := by ring
    omega
  exact le_trans hNA h108

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.add_one_le_exp (-1 / 2 : ℝ)
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    have hneg : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    linarith
  have hexp_pos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
  linarith

private lemma log_three_le_two : Real.log 3 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have h3 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  linarith

private lemma three_hundred_mul_le_three_pow (k : ℕ) (hk : 10 ≤ k) : 300 * k ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 300 * (k + 1) ≤ 3 * (300 * k) := by omega
    have h2 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    omega

private lemma sum_inv_primes_Ioc_ge (j : ℕ) (hj : 100 ≤ j) :
    Real.log 2 / (6 * ((j + 1 : ℕ) : ℝ) * Real.log 3) ≤
      ∑ p ∈ (Finset.Ioc (3 ^ j) (3 ^ (j + 1))).filter Nat.Prime, (1 / (p : ℝ)) := by
  set M : ℕ := 3 ^ j
  have h3M : 3 ^ (j + 1) = 3 * M := by dsimp only [M]; ring
  have hM_pos : 0 < M := pow_pos (by decide) j
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
  have hlog3_le : Real.log 3 ≤ 2 := log_three_le_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have htheta_diff :
      Chebyshev.theta (3 * M : ℕ) - Chebyshev.theta (M : ℕ) =
        ∑ p ∈ (Finset.Ioc M (3 * M)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hu : (Finset.Ioc 0 (3 * M)).filter Nat.Prime =
        (Finset.Ioc 0 M).filter Nat.Prime ∪ (Finset.Ioc M (3 * M)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
      constructor
      · rintro ⟨⟨hp0, hp3⟩, hpr⟩
        rcases le_or_gt p M with h | h
        · exact Or.inl ⟨⟨hp0, h⟩, hpr⟩
        · exact Or.inr ⟨⟨h, hp3⟩, hpr⟩
      · rintro (⟨⟨hp0, hpM⟩, hpr⟩ | ⟨⟨hpM, hp3⟩, hpr⟩)
        · exact ⟨⟨hp0, by omega⟩, hpr⟩
        · exact ⟨⟨by omega, hp3⟩, hpr⟩
    have hdisj : Disjoint ((Finset.Ioc 0 M).filter Nat.Prime)
        ((Finset.Ioc M (3 * M)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2
      omega
    rw [hu, Finset.sum_union hdisj]
    ring
  have htheta_hi : Chebyshev.theta (M : ℕ) ≤ 2 * (M : ℝ) * Real.log 2 := by
    have h1 := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [hlog4] at h1
    linarith
  have htheta_lo :
      ((3 * M : ℕ) : ℝ) * Real.log 2 - Real.log ((3 * M : ℕ) + 1) -
        2 * Real.sqrt ((3 * M : ℕ) : ℝ) * Real.log ((3 * M : ℕ) : ℝ) ≤
      Chebyshev.theta (3 * M : ℕ) := Chebyshev.theta_ge (3 * M)
  have hlog3M : Real.log ((3 * M : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log 3 := by
    have hcast : ((3 * M : ℕ) : ℝ) = (3 : ℝ) ^ (j + 1) := by
      rw [← h3M]; push_cast; rfl
    rw [hcast, Real.log_pow]
  have hlog3M1_le : Real.log (((3 * M : ℕ) : ℝ) + 1) ≤ 2 * ((j + 2 : ℕ) : ℝ) := by
    have hle_nat : 3 * M + 1 ≤ 3 ^ (j + 2) := by
      have : 3 ^ (j + 2) = 3 * (3 * M) := by dsimp only [M]; ring
      omega
    have hle_r : ((3 * M : ℕ) : ℝ) + 1 ≤ (3 : ℝ) ^ (j + 2) := by exact_mod_cast hle_nat
    have h1 : Real.log (((3 * M : ℕ) : ℝ) + 1) ≤ Real.log ((3 : ℝ) ^ (j + 2)) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).2 hle_r
    rw [Real.log_pow] at h1
    have h2 : ((j + 2 : ℕ) : ℝ) * Real.log 3 ≤ ((j + 2 : ℕ) : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hlog3_le (by positivity)
    linarith
  have hsqrt_le : Real.sqrt ((3 * M : ℕ) : ℝ) ≤ (3 : ℝ) ^ (j / 2 + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hle_nat : 3 * M ≤ (3 ^ (j / 2 + 1)) ^ 2 := by
      rw [← h3M, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hle_nat
  have herr_nat : 100 * (j + 2) * 3 ^ (j / 2 + 1) ≤ M := by
    set k : ℕ := j - (j / 2 + 1)
    have hk10 : 10 ≤ k := by omega
    have h3k := three_hundred_mul_le_three_pow k hk10
    have hj_le : 100 * (j + 2) ≤ 300 * k := by omega
    have hpow : 3 ^ k * 3 ^ (j / 2 + 1) = M := by
      dsimp only [M]
      rw [← pow_add, show k + (j / 2 + 1) = j by omega]
    calc
      100 * (j + 2) * 3 ^ (j / 2 + 1) ≤ 300 * k * 3 ^ (j / 2 + 1) :=
        Nat.mul_le_mul_right _ hj_le
      _ ≤ 3 ^ k * 3 ^ (j / 2 + 1) := Nat.mul_le_mul_right _ h3k
      _ = M := hpow
  have herr_r : 100 * ((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1) ≤ (M : ℝ) := by
    exact_mod_cast herr_nat
  have hsqrt_term :
      2 * Real.sqrt ((3 * M : ℕ) : ℝ) * Real.log ((3 * M : ℕ) : ℝ) ≤
        4 * ((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1) := by
    have hlog_le : Real.log ((3 * M : ℕ) : ℝ) ≤ 2 * ((j + 2 : ℕ) : ℝ) := by
      rw [hlog3M]
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ j + 2)
      nlinarith
    have hlog_nonneg : 0 ≤ Real.log ((3 * M : ℕ) : ℝ) := by
      rw [hlog3M]; positivity
    have h1 : Real.sqrt ((3 * M : ℕ) : ℝ) * Real.log ((3 * M : ℕ) : ℝ) ≤
        (3 : ℝ) ^ (j / 2 + 1) * (2 * ((j + 2 : ℕ) : ℝ)) :=
      mul_le_mul hsqrt_le hlog_le hlog_nonneg (by positivity)
    have hL : 2 * Real.sqrt ((3 * M : ℕ) : ℝ) * Real.log ((3 * M : ℕ) : ℝ) =
        2 * (Real.sqrt ((3 * M : ℕ) : ℝ) * Real.log ((3 * M : ℕ) : ℝ)) := by ring
    have hR : 2 * ((3 : ℝ) ^ (j / 2 + 1) * (2 * ((j + 2 : ℕ) : ℝ))) =
        4 * ((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1) := by ring
    linarith
  have hsum_log_ge :
      (M : ℝ) * Real.log 2 / 2 ≤
        ∑ p ∈ (Finset.Ioc M (3 * M)).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [← htheta_diff]
    have h3M_cast : ((3 * M : ℕ) : ℝ) = 3 * (M : ℝ) := by push_cast; ring
    have hpow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ (j / 2 + 1) := by
      exact_mod_cast Nat.one_le_pow (j / 2 + 1) 3 (by decide)
    have hj_pos : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
    have h2j_le : 2 * ((j + 2 : ℕ) : ℝ) ≤ 2 * (((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1)) := by
      nlinarith
    have hMlog2 : (M : ℝ) / 4 ≤ (M : ℝ) * Real.log 2 / 2 := by nlinarith
    have herr_norm : 100 * (((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1)) ≤ (M : ℝ) := by
      have : 100 * (((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1)) =
          100 * ((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1) := by ring
      linarith
    have hsqrt_norm : 2 * Real.sqrt ((3 * M : ℕ) : ℝ) * Real.log ((3 * M : ℕ) : ℝ) ≤
        4 * (((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1)) := by
      have : 4 * (((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1)) =
          4 * ((j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (j / 2 + 1) := by ring
      linarith
    have hdiff_log2 : 3 * (M : ℝ) * Real.log 2 - 2 * (M : ℝ) * Real.log 2 =
        (M : ℝ) * Real.log 2 := by ring
    rw [h3M_cast] at htheta_lo
    linarith
  have hsum_log_le :
      ∑ p ∈ (Finset.Ioc M (3 * M)).filter Nat.Prime, Real.log (p : ℝ) ≤
        (3 * (M : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 3)) *
          ∑ p ∈ (Finset.Ioc M (3 * M)).filter Nat.Prime, (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
    have hp_le_r : (p : ℝ) ≤ ((3 * M : ℕ) : ℝ) := by exact_mod_cast hp.1.2
    have hlogp_le : Real.log (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.log 3 := by
      rw [← hlog3M]
      exact (Real.log_le_log_iff hp_pos_r (by positivity)).2 hp_le_r
    have h1_le : (1 : ℝ) ≤ 3 * (M : ℝ) * (1 / (p : ℝ)) := by
      rw [show 3 * (M : ℝ) * (1 / (p : ℝ)) = (3 * (M : ℝ)) / (p : ℝ) by ring,
        le_div_iff₀ hp_pos_r, one_mul]
      have : ((3 * M : ℕ) : ℝ) = 3 * (M : ℝ) := by push_cast; ring
      linarith
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    have hprod : Real.log (p : ℝ) * 1 ≤
        (((j + 1 : ℕ) : ℝ) * Real.log 3) * (3 * (M : ℝ) * (1 / (p : ℝ))) :=
      mul_le_mul hlogp_le h1_le zero_le_one (by positivity)
    have hrhs : (((j + 1 : ℕ) : ℝ) * Real.log 3) * (3 * (M : ℝ) * (1 / (p : ℝ))) =
        3 * (M : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 3) * (1 / (p : ℝ)) := by ring
    linarith
  rw [h3M]
  have hden_pos : (0 : ℝ) < 6 * ((j + 1 : ℕ) : ℝ) * Real.log 3 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hcomb : (M : ℝ) * Real.log 2 / 2 ≤
      3 * (M : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 3) *
        ∑ p ∈ (Finset.Ioc M (3 * M)).filter Nat.Prime, (1 / (p : ℝ)) :=
    le_trans hsum_log_ge hsum_log_le
  have hM_mul : (M : ℝ) * Real.log 2 ≤
      (M : ℝ) * (∑ p ∈ (Finset.Ioc M (3 * M)).filter Nat.Prime, (1 / (p : ℝ)) *
        (6 * ((j + 1 : ℕ) : ℝ) * Real.log 3)) := by
    have hrew : (M : ℝ) * (∑ p ∈ (Finset.Ioc M (3 * M)).filter Nat.Prime, (1 / (p : ℝ)) *
        (6 * ((j + 1 : ℕ) : ℝ) * Real.log 3)) =
        2 * (3 * (M : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 3) *
          ∑ p ∈ (Finset.Ioc M (3 * M)).filter Nat.Prime, (1 / (p : ℝ))) := by
      rw [← Finset.sum_mul]
      ring
    rw [hrew]
    linarith
  rw [← Finset.sum_mul] at hM_mul
  exact le_of_mul_le_mul_left hM_mul hM_pos_r

private lemma sum_primes_Ioc_telescope (a k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k),
        ∑ p ∈ (Finset.Ioc (3 ^ j) (3 ^ (j + 1))).filter Nat.Prime, (1 / (p : ℝ)) =
      ∑ p ∈ (Finset.Ioc (3 ^ a) (3 ^ (a + k))).filter Nat.Prime, (1 / (p : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hico : Finset.Ico a (a + (k + 1)) = insert (a + k) (Finset.Ico a (a + k)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + k ∉ Finset.Ico a (a + k) := by
      simp only [Finset.mem_Ico]
      omega
    have hioc : (Finset.Ioc (3 ^ a) (3 ^ (a + (k + 1)))).filter Nat.Prime =
        (Finset.Ioc (3 ^ a) (3 ^ (a + k))).filter Nat.Prime ∪
        (Finset.Ioc (3 ^ (a + k)) (3 ^ (a + k + 1))).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
      have hpow1 : 3 ^ a ≤ 3 ^ (a + k) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow2 : 3 ^ (a + k) ≤ 3 ^ (a + k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have heq : a + (k + 1) = a + k + 1 := by omega
      rw [heq]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases le_or_gt p (3 ^ (a + k)) with h | h
        · exact Or.inl ⟨⟨h1, h⟩, hp⟩
        · exact Or.inr ⟨⟨h, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, le_trans h2 hpow2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hpow1 h1, h2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc (3 ^ a) (3 ^ (a + k))).filter Nat.Prime)
        ((Finset.Ioc (3 ^ (a + k)) (3 ^ (a + k + 1))).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2
      omega
    rw [hico, Finset.sum_insert hnotmem, ih, hioc, Finset.sum_union hdisj, add_comm]

private lemma sum_inv_primes_band_ge (L : ℕ) (hL : 10 ≤ L) :
    (1 / 288 : ℝ) ≤
      ∑ p ∈ (Finset.Ioc (3 ^ (10 * L + 1)) (3 ^ (11 * L + 1))).filter Nat.Prime,
        (1 / (p : ℝ)) := by
  have heq_end : 10 * L + 1 + L = 11 * L + 1 := by omega
  rw [← heq_end, ← sum_primes_Ioc_telescope (10 * L + 1) L]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
  have hlog3_le : Real.log 3 ≤ 2 := log_three_le_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hterm_ge : ∀ j ∈ Finset.Ico (10 * L + 1) (10 * L + 1 + L),
      (1 / (288 * (L : ℝ))) ≤
        ∑ p ∈ (Finset.Ioc (3 ^ j) (3 ^ (j + 1))).filter Nat.Prime, (1 / (p : ℝ)) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have h1 := sum_inv_primes_Ioc_ge j (by omega)
    have hj_le : ((j + 1 : ℕ) : ℝ) ≤ 12 * (L : ℝ) := by
      have : j + 1 ≤ 12 * L := by omega
      exact_mod_cast this
    have hden_le : 6 * ((j + 1 : ℕ) : ℝ) * Real.log 3 ≤ 144 * (L : ℝ) := by nlinarith
    have hden_pos : (0 : ℝ) < 6 * ((j + 1 : ℕ) : ℝ) * Real.log 3 := by positivity
    have h2 : (1 / (288 * (L : ℝ))) ≤ Real.log 2 / (6 * ((j + 1 : ℕ) : ℝ) * Real.log 3) := by
      rw [le_div_iff₀ hden_pos,
        show (1 / (288 * (L : ℝ))) * (6 * ((j + 1 : ℕ) : ℝ) * Real.log 3) =
          (6 * ((j + 1 : ℕ) : ℝ) * Real.log 3) / (288 * (L : ℝ)) by ring,
        div_le_iff₀ (by positivity : (0 : ℝ) < 288 * (L : ℝ))]
      have hmid : (1 / 2 : ℝ) * (288 * (L : ℝ)) ≤ Real.log 2 * (288 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog2_ge (by positivity)
      linarith
    exact le_trans h2 h1
  have hsum := Finset.sum_le_sum hterm_ge
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico,
    show 10 * L + 1 + L - (10 * L + 1) = L by omega] at hsum
  have hcancel : (L : ℝ) * (1 / (288 * (L : ℝ))) = 1 / 288 := by
    have hL0 : (L : ℝ) ≠ 0 := hL_pos.ne'
    have hmul : (L : ℝ) * (1 / (288 * (L : ℝ))) * (288 * (L : ℝ)) =
        (1 / 288 : ℝ) * (288 * (L : ℝ)) := by
      calc
        (L : ℝ) * (1 / (288 * (L : ℝ))) * (288 * (L : ℝ))
          = (L : ℝ) * (1 / (288 * (L : ℝ)) * (288 * (L : ℝ))) := by ring
        _ = (L : ℝ) * 1 := by rw [div_mul_cancel₀ 1 (by positivity)]
        _ = (1 / 288 : ℝ) * (288 * (L : ℝ)) := by ring
    exact mul_right_cancel₀ (by positivity : (288 * (L : ℝ)) ≠ 0) hmul
  linarith

private lemma density_ge_const (L : ℕ) (hL : 10 ≤ L) :
    (1 / 124416 : ℝ) ≤
      (((Finset.Icc 1 (3 ^ (25 * L))).filter
        (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k))).card : ℝ) /
      ((3 ^ (25 * L) : ℕ) : ℝ) := by
  classical
  set N : ℕ := 3 ^ (25 * L)
  have hN_pos : 0 < N := pow_pos (by decide) (25 * L)
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let P : Finset ℕ := (Finset.Ioc (3 ^ (10 * L + 1)) (3 ^ (11 * L + 1))).filter Nat.Prime
  let E : Finset ℕ := (Finset.Icc 1 N).filter
    (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k))
  have hdouble :
      ∑ p ∈ P, (E.filter (fun k => p ∣ OMA.S_oeis_a067348.hex k)).card ≤ 4 * E.card := by
    rw [sum_filter_comm P E (fun p k => p ∣ OMA.S_oeis_a067348.hex k)]
    have hconst : 4 * E.card = ∑ _k ∈ E, 4 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hconst]
    apply Finset.sum_le_sum
    intro k hk
    simp only [E, Finset.mem_filter, Finset.mem_Icc] at hk
    set Sk : Finset ℕ := P.filter (fun p => p ∣ OMA.S_oeis_a067348.hex k)
    have hprod_dvd : (∏ p ∈ Sk, p) ∣ OMA.S_oeis_a067348.hex k := by
      apply prod_primes_dvd
      intro p hp
      simp only [Sk, P, Finset.mem_filter] at hp
      exact ⟨hp.1.2, hp.2⟩
    have hhex_pos : 0 < OMA.S_oeis_a067348.hex k := by
      unfold OMA.S_oeis_a067348.hex
      have : 1 ≤ 2 * k - 1 := by omega
      nlinarith
    have hprod_le : (∏ p ∈ Sk, p) ≤ OMA.S_oeis_a067348.hex k :=
      Nat.le_of_dvd hhex_pos hprod_dvd
    have hhex_lt : OMA.S_oeis_a067348.hex k < 2 * N ^ 2 := by
      unfold OMA.S_oeis_a067348.hex
      have : 2 * k - 1 < 2 * N := by omega
      nlinarith
    have hpow_le : (3 ^ (10 * L + 1)) ^ Sk.card ≤ ∏ p ∈ Sk, p := by
      have h1 : (3 ^ (10 * L + 1)) ^ Sk.card = ∏ _p ∈ Sk, (3 ^ (10 * L + 1)) := by
        rw [Finset.prod_const]
      rw [h1]
      apply Finset.prod_le_prod'
      intro p hp
      simp only [Sk, P, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact hp.1.1.1.le
    have hlt5 : 2 * N ^ 2 < (3 ^ (10 * L + 1)) ^ 5 := by
      have hN2 : N ^ 2 = 3 ^ (50 * L) := by
        dsimp only [N]; rw [← pow_mul]; congr 1; ring
      have h5 : (3 ^ (10 * L + 1)) ^ 5 = 243 * 3 ^ (50 * L) := by
        rw [← pow_mul, show (10 * L + 1) * 5 = 5 + 50 * L by ring, pow_add]
        norm_num
      have : 0 < 3 ^ (50 * L) := pow_pos (by decide) _
      omega
    by_contra hgt
    push_neg at hgt
    have h5le : (3 ^ (10 * L + 1)) ^ 5 ≤ (3 ^ (10 * L + 1)) ^ Sk.card :=
      Nat.pow_le_pow_right (by positivity) hgt
    omega
  have hper_prime : ∀ p ∈ P,
      (N : ℝ) / (108 * (p : ℝ)) ≤
        ((E.filter (fun k => p ∣ OMA.S_oeis_a067348.hex k)).card : ℝ) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, hp_prime⟩
    have hp1000 : 1000 < p := by
      have h310 : 1000 < 3 ^ 10 := by decide
      have hpow : 3 ^ 10 ≤ 3 ^ (10 * L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    set A : ℕ := N / (2 * p ^ 2)
    have hAN : 2 * A * p ^ 2 ≤ N := by
      have hdiv := Nat.div_add_mod N (2 * p ^ 2)
      have : 2 * A * p ^ 2 = 2 * p ^ 2 * A := by ring
      omega
    have hA30 : 30 ≤ A := by
      have hp2_le : 2 * p ^ 2 ≤ 18 * 3 ^ (22 * L) := by
        have h1 : p ^ 2 ≤ (3 ^ (11 * L + 1)) ^ 2 := Nat.pow_le_pow_left hp_hi 2
        have h2 : (3 ^ (11 * L + 1)) ^ 2 = 9 * 3 ^ (22 * L) := by
          rw [← pow_mul, show (11 * L + 1) * 2 = 2 + 22 * L by ring, pow_add]
          norm_num
        omega
      have hN_ge : 30 * (2 * p ^ 2) ≤ N := by
        have h330 : 30 * 18 ≤ 3 ^ (3 * L) := by
          have : 30 * 18 ≤ 3 ^ 30 := by decide
          exact le_trans this (Nat.pow_le_pow_right (by decide) (by omega))
        have hN_eq : N = 3 ^ (3 * L) * 3 ^ (22 * L) := by
          dsimp only [N]; rw [← pow_add]; congr 1; omega
        calc
          30 * (2 * p ^ 2) ≤ 30 * (18 * 3 ^ (22 * L)) := Nat.mul_le_mul_left 30 hp2_le
          _ = (30 * 18) * 3 ^ (22 * L) := by ring
          _ ≤ 3 ^ (3 * L) * 3 ^ (22 * L) := Nat.mul_le_mul_right _ h330
          _ = N := hN_eq.symm
      have hdiv := Nat.div_add_mod N (2 * p ^ 2)
      have hmod_lt := Nat.mod_lt N (by nlinarith : 0 < 2 * p ^ 2)
      by_contra hlt
      have hA_le : A + 1 ≤ 30 := by omega
      have hmul := Nat.mul_le_mul_right (2 * p ^ 2) hA_le
      have hrew : (2 * p ^ 2) * A + 2 * p ^ 2 = (A + 1) * (2 * p ^ 2) := by ring
      omega
    have hNA : N ≤ 4 * (A - 1) * p ^ 2 := by
      have hdiv := Nat.div_add_mod N (2 * p ^ 2)
      have hmod_lt := Nat.mod_lt N (by nlinarith : 0 < 2 * p ^ 2)
      have hrew : (2 * p ^ 2) * A + 2 * p ^ 2 = (A + 1) * (2 * p ^ 2) := by ring
      have h2A1 : N < (A + 1) * (2 * p ^ 2) := by omega
      have hlin : (A + 1) * 2 ≤ 4 * (A - 1) := by omega
      have hmul : ((A + 1) * 2) * p ^ 2 ≤ (4 * (A - 1)) * p ^ 2 :=
        Nat.mul_le_mul_right (p ^ 2) hlin
      have hL : (A + 1) * (2 * p ^ 2) = ((A + 1) * 2) * p ^ 2 := by ring
      omega
    have hAp : 100 * A ^ 2 < p := by
      have hp2_ge : 3 ^ (20 * L + 2) ≤ p ^ 2 := by
        have h1 : (3 ^ (10 * L + 1)) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_lo.le 2
        have h2 : (3 ^ (10 * L + 1)) ^ 2 = 3 ^ (20 * L + 2) := by
          rw [← pow_mul]; congr 1; ring
        omega
      have h2A_le : 2 * A ≤ 3 ^ (5 * L - 2) := by
        have hN_eq : N = 3 ^ (5 * L - 2) * 3 ^ (20 * L + 2) := by
          dsimp only [N]; rw [← pow_add]; congr 1; omega
        have hmul : (2 * A) * 3 ^ (20 * L + 2) ≤ 3 ^ (5 * L - 2) * 3 ^ (20 * L + 2) := by
          calc
            (2 * A) * 3 ^ (20 * L + 2) ≤ (2 * A) * p ^ 2 := Nat.mul_le_mul_left _ hp2_ge
            _ = 2 * A * p ^ 2 := by ring
            _ ≤ N := hAN
            _ = 3 ^ (5 * L - 2) * 3 ^ (20 * L + 2) := hN_eq
        have hpos : 0 < 3 ^ (20 * L + 2) := pow_pos (by decide) _
        by_contra hlt
        have h1 : (3 ^ (5 * L - 2) + 1) * 3 ^ (20 * L + 2) ≤ (2 * A) * 3 ^ (20 * L + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at h1
        omega
      have h4A2 : 4 * A ^ 2 ≤ 3 ^ (10 * L - 4) := by
        have h1 : (2 * A) ^ 2 ≤ (3 ^ (5 * L - 2)) ^ 2 := Nat.pow_le_pow_left h2A_le 2
        have h2 : (3 ^ (5 * L - 2)) ^ 2 = 3 ^ (10 * L - 4) := by
          rw [← pow_mul]; congr 1; omega
        have h3 : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
        omega
      have h100 : 100 * A ^ 2 < 3 ^ (10 * L + 1) := by
        have hpow : 3 ^ (10 * L + 1) = 243 * 3 ^ (10 * L - 4) := by
          rw [show 10 * L + 1 = 5 + (10 * L - 4) by omega, pow_add]
          norm_num
        have hpos : 0 < 3 ^ (10 * L - 4) := pow_pos (by decide) _
        omega
      omega
    have hnat := prime_exceptions_ge hp_prime hp1000 hA30 hAp hAN hNA
    have heq_set : E.filter (fun k => p ∣ OMA.S_oeis_a067348.hex k) =
        (Finset.Icc 1 N).filter
          (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k) ∧
            p ∣ OMA.S_oeis_a067348.hex k) := by
      ext k
      simp only [E, Finset.mem_filter]
      tauto
    rw [heq_set]
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 108 * (p : ℝ))]
    have hnat_r : (N : ℝ) ≤
        108 * (p : ℝ) * (((Finset.Icc 1 N).filter
          (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k) ∧
            p ∣ OMA.S_oeis_a067348.hex k)).card : ℝ) := by
      exact_mod_cast hnat
    rw [mul_comm]
    exact hnat_r
  have hsum_le :
      ∑ p ∈ P, (N : ℝ) / (108 * (p : ℝ)) ≤ 4 * (E.card : ℝ) := by
    have h1 := Finset.sum_le_sum hper_prime
    have h2 : ∑ p ∈ P, ((E.filter (fun k => p ∣ OMA.S_oeis_a067348.hex k)).card : ℝ) ≤
        4 * (E.card : ℝ) := by
      have hcast0 : ((∑ p ∈ P, (E.filter (fun k => p ∣ OMA.S_oeis_a067348.hex k)).card : ℕ) : ℝ) ≤
          ((4 * E.card : ℕ) : ℝ) := Nat.cast_le.2 hdouble
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hcast0
    exact le_trans h1 h2
  have hsum_rew :
      ∑ p ∈ P, (N : ℝ) / (108 * (p : ℝ)) = ((N : ℝ) / 108) * ∑ p ∈ P, (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [P, Finset.mem_filter] at hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.2.ne_zero
    have h1 : (N : ℝ) / (108 * (p : ℝ)) * (108 * (p : ℝ)) =
        (N : ℝ) / 108 * (1 / (p : ℝ)) * (108 * (p : ℝ)) := by
      rw [div_mul_cancel₀ _ (by positivity)]
      calc
        (N : ℝ) = (N : ℝ) * (1 / (p : ℝ) * (p : ℝ)) := by
          rw [div_mul_cancel₀ 1 hp0, mul_one]
        _ = (N : ℝ) / 108 * (1 / (p : ℝ)) * (108 * (p : ℝ)) := by ring
    exact mul_right_cancel₀ (by positivity : (108 * (p : ℝ)) ≠ 0) h1
  have hband : (1 / 288 : ℝ) ≤ ∑ p ∈ P, (1 / (p : ℝ)) := sum_inv_primes_band_ge L hL
  have h4E : ((N : ℝ) / 108) * (1 / 288 : ℝ) ≤ 4 * (E.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hband (by positivity : (0 : ℝ) ≤ (N : ℝ) / 108)
    rw [← hsum_rew] at hmul
    exact le_trans hmul hsum_le
  rw [le_div_iff₀ hN_pos_r]
  change (1 / 124416 : ℝ) * (N : ℝ) ≤ (E.card : ℝ)
  linarith

end OMA.P_oeis_a067348

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a067348.main) := by
  intro hmain
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Icc 1 N).filter
        (fun k => ¬ OMA.S_oeis_a067348.IsTerm (2 * OMA.S_oeis_a067348.hex k))).card : ℝ) / N <
      (1 / 124416 : ℝ) :=
    (tendsto_order.1 hmain).2 (1 / 124416 : ℝ) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  let L : ℕ := max 10 N₀
  have hL10 : 10 ≤ L := le_max_left 10 N₀
  have hN₀_le : N₀ ≤ 3 ^ (25 * L) := by
    have hL_ge : N₀ ≤ L := le_max_right 10 N₀
    have hpow : ∀ n : ℕ, n ≤ 3 ^ n := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        have : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
        have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
        omega
    have h1 := hpow (25 * L)
    omega
  have hlt := hN₀ (3 ^ (25 * L)) hN₀_le
  have hge := OMA.P_oeis_a067348.density_ge_const L hL10
  linarith
