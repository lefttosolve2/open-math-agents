import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1
-- Credit: @alecsadl3r-eng
-- Proof: Legendre digit sums. With s the binary digit sum, v2(centralBinom n) = s n and
-- v2(descFactorial (a+L) L) + s(a+L) = L + s a. Writing a = 2^T h + r, the index a is good
-- whenever r + L < 2^T and s h >= L + 2^T. The exceptions are counted through a -> (a / 2^T, a % 2^T),
-- and #{h < 2^K : s h < c} <= (K+1)^c by induction on K, which is o(2^K).

namespace OMAW5Dyadic

open Finset

/-- binary digit sum -/
abbrev s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma s2_two_mul_add (x b : ℕ) (hb : b < 2) : s2 (2 * x + b) = b + s2 x := by
  rcases Nat.eq_zero_or_pos (2 * x + b) with h | h
  · have hx : x = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hx; subst hb0; simp [s2]
  · unfold s2
    rw [Nat.digits_def' (by norm_num) h]
    have h1 : (2 * x + b) % 2 = b := by omega
    have h2 : (2 * x + b) / 2 = x := by omega
    rw [h1, h2, List.sum_cons]

lemma s2_eq (n : ℕ) : s2 n = n % 2 + s2 (n / 2) := by
  have := s2_two_mul_add (n / 2) (n % 2) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at this
  exact this

lemma s2_split (T : ℕ) : ∀ h r : ℕ, r < 2 ^ T → s2 (2 ^ T * h + r) = s2 h + s2 r := by
  induction T with
  | zero =>
    intro h r hr
    have : r = 0 := by simpa using hr
    subst this; simp [s2]
  | succ T ih =>
    intro h r hr
    have hr' : r / 2 < 2 ^ T := by
      rw [pow_succ] at hr; omega
    have e : 2 ^ (T + 1) * h + r = 2 * (2 ^ T * h + r / 2) + r % 2 := by
      rw [pow_succ]; have := Nat.div_add_mod r 2; ring_nf; omega
    rw [e, s2_two_mul_add _ _ (Nat.mod_lt _ (by norm_num)), ih h (r / 2) hr', s2_eq r]
    ring

lemma vfact (n : ℕ) : padicValNat 2 n.factorial + s2 n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) (hp := ⟨Nat.prime_two⟩) n
  have hle : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n
  simp only [Nat.add_one_sub_one, one_mul] at h
  show _ + (Nat.digits 2 n).sum = n
  omega

lemma vcb (n : ℕ) : padicValNat 2 n.centralBinom = s2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rwa [show 2 * n - n = n by omega] at this
  have hc : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hf : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hv := congrArg (padicValNat 2) e
  rw [padicValNat.mul (mul_ne_zero hc hf) hf, padicValNat.mul hc hf] at hv
  have h1 := vfact n
  have h2 := vfact (2 * n)
  have h3 : s2 (2 * n) = s2 n := by
    have := s2_two_mul_add n 0 (by norm_num); simpa using this
  omega

lemma vdesc (a L : ℕ) :
    padicValNat 2 ((a + L).descFactorial L) + s2 (a + L) = L + s2 a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e := Nat.factorial_mul_descFactorial (n := a + L) (k := L) (by omega)
  rw [show a + L - L = a by omega] at e
  have hd : (a + L).descFactorial L ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hv := congrArg (padicValNat 2) e
  rw [padicValNat.mul (Nat.factorial_ne_zero a) hd] at hv
  have h1 := vfact a
  have h2 := vfact (a + L)
  omega

lemma good (L T a : ℕ) (hr : a % 2 ^ T + L < 2 ^ T) (hs : L + 2 ^ T ≤ s2 (a / 2 ^ T)) :
    ¬ ((a + L).centralBinom.factorization 2 < ((a + L).descFactorial L).factorization 2) := by
  rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two, vcb]
  have hQ : 0 < 2 ^ T := by positivity
  set h := a / 2 ^ T
  set r := a % 2 ^ T
  have ea : a = 2 ^ T * h + r := (Nat.div_add_mod a (2 ^ T)).symm
  have hrlt : r < 2 ^ T := Nat.mod_lt _ hQ
  have sa : s2 a = s2 h + s2 r := by rw [ea]; exact s2_split T h r hrlt
  have saL : s2 (a + L) = s2 h + s2 (r + L) := by
    rw [ea, add_assoc]; exact s2_split T h (r + L) hr
  have sr : s2 r ≤ r := Nat.digit_sum_le 2 r
  have hv := vdesc a L
  omega

lemma cnt (K : ℕ) : ∀ c : ℕ, ((range (2 ^ K)).filter (fun h => s2 h < c)).card ≤ (K + 1) ^ c := by
  induction K with
  | zero =>
    intro c
    calc _ ≤ (range (2 ^ 0)).card := card_filter_le _ _
      _ = 1 := by simp
      _ ≤ _ := by simp
  | succ K ih =>
    intro c
    rcases c with _ | c
    · simp
    · have hsub : (range (2 ^ (K + 1))).filter (fun h => s2 h < c + 1) ⊆
          ((range (2 ^ K)).filter (fun h => s2 h < c + 1)).image (fun q => 2 * q) ∪
          ((range (2 ^ K)).filter (fun h => s2 h < c)).image (fun q => 2 * q + 1) := by
        intro h hh
        simp only [mem_filter, mem_range] at hh
        have e := s2_eq h
        simp only [mem_union, mem_image, mem_filter, mem_range]
        rcases Nat.mod_two_eq_zero_or_one h with h0 | h1
        · left; refine ⟨h / 2, ⟨?_, ?_⟩, ?_⟩
          · rw [pow_succ] at hh; omega
          · omega
          · omega
        · right; refine ⟨h / 2, ⟨?_, ?_⟩, ?_⟩
          · rw [pow_succ] at hh; omega
          · omega
          · omega
      calc _ ≤ _ := card_le_card hsub
        _ ≤ _ := card_union_le _ _
        _ ≤ ((range (2 ^ K)).filter (fun h => s2 h < c + 1)).card +
            ((range (2 ^ K)).filter (fun h => s2 h < c)).card :=
            add_le_add card_image_le card_image_le
        _ ≤ (K + 1) ^ (c + 1) + (K + 1) ^ c := add_le_add (ih _) (ih _)
        _ ≤ (K + 1 + 1) ^ (c + 1) := by
            have h0 : (K + 1) ^ c ≤ (K + 1 + 1) ^ c := Nat.pow_le_pow_left (by omega) c
            have h1 := Nat.mul_le_mul_right (K + 1 + 1) h0
            rw [pow_succ, pow_succ]
            nlinarith

/-- counting via the map a ↦ (a / Q, a % Q) -/
lemma divmod_card (N Q : ℕ) (hQ : 0 < Q) (P : ℕ → ℕ → Prop) [DecidablePred (fun x : ℕ × ℕ => P x.1 x.2)]
    [DecidablePred (fun a : ℕ => P (a / Q) (a % Q))] :
    ((range N).filter (fun a => P (a / Q) (a % Q))).card ≤
      (((range (N / Q + 1)) ×ˢ (range Q)).filter (fun x : ℕ × ℕ => P x.1 x.2)).card := by
  apply card_le_card_of_injOn (fun a => (a / Q, a % Q))
  · intro a ha
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq]
    refine ⟨⟨?_, Nat.mod_lt _ hQ⟩, ha.2⟩
    have := Nat.div_le_div_right (c := Q) ha.1.le
    omega
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rw [← Nat.div_add_mod a Q, ← Nat.div_add_mod b Q, hab.1, hab.2]

lemma count1 (N Q L : ℕ) (hQ : 0 < Q) :
    ((range N).filter (fun a => Q ≤ a % Q + L)).card ≤ (N / Q + 1) * L := by
  have h := divmod_card N Q hQ (fun _ y => Q ≤ y + L)
  refine h.trans ?_
  have hsub : ((range (N / Q + 1)) ×ˢ (range Q)).filter (fun x : ℕ × ℕ => Q ≤ x.2 + L) ⊆
      (range (N / Q + 1)) ×ˢ ((range Q).filter (fun y => Q ≤ y + L)) := by
    intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  refine (card_le_card hsub).trans ?_
  rw [card_product, card_range]
  apply Nat.mul_le_mul_left
  have h2 : (range Q).filter (fun y => Q ≤ y + L) ⊆ Ico (Q - L) Q := by
    intro y hy
    simp only [mem_filter, mem_range, mem_Ico] at hy ⊢
    omega
  refine (card_le_card h2).trans ?_
  rw [Nat.card_Ico]; omega

lemma count2 (N Q c : ℕ) (hQ : 0 < Q) :
    ((range N).filter (fun a => s2 (a / Q) < c)).card ≤
      ((range (N / Q + 1)).filter (fun h => s2 h < c)).card * Q := by
  have h := divmod_card N Q hQ (fun x _ => s2 x < c)
  refine h.trans ?_
  have hsub : ((range (N / Q + 1)) ×ˢ (range Q)).filter (fun x : ℕ × ℕ => s2 x.1 < c) ⊆
      ((range (N / Q + 1)).filter (fun h => s2 h < c)) ×ˢ (range Q) := by
    intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
  refine (card_le_card hsub).trans ?_
  rw [card_product, card_range]

lemma cntH (H c : ℕ) : ((range H).filter (fun h => s2 h < c)).card ≤ (Nat.log 2 H + 2) ^ c := by
  have hsub : (range H).filter (fun h => s2 h < c) ⊆
      (range (2 ^ (Nat.log 2 H + 1))).filter (fun h => s2 h < c) := by
    intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨lt_trans hx.1 (Nat.lt_pow_succ_log_self (by norm_num) H), hx.2⟩
  exact (card_le_card hsub).trans (cnt _ c)

lemma poly_exp (C c : ℕ) : ∃ K0 : ℕ, ∀ K ≥ K0, C * (K + 2) ^ c ≤ 2 ^ K := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt c (r := (2 : ℝ)) one_lt_two
  have hε : (0 : ℝ) < 1 / (4 * (C : ℝ) + 4) := by positivity
  have hev := (tendsto_order.1 ht).2 _ hε
  rcases Filter.eventually_atTop.1 hev with ⟨n0, hn0⟩
  refine ⟨n0, fun K hK => ?_⟩
  have h := hn0 (K + 2) (by omega)
  have hpos : (0 : ℝ) < 2 ^ (K + 2) := by positivity
  rw [div_lt_iff₀ hpos] at h
  have h4 : (4 * (C : ℝ) + 4) * ((((K + 2 : ℕ) : ℝ)) ^ c) < 2 ^ (K + 2) := by
    have := mul_lt_mul_of_pos_left h (show (0:ℝ) < 4 * (C : ℝ) + 4 by positivity)
    calc (4 * (C : ℝ) + 4) * ((((K + 2 : ℕ) : ℝ)) ^ c)
        < (4 * (C : ℝ) + 4) * (1 / (4 * (C : ℝ) + 4) * 2 ^ (K + 2)) := this
      _ = 2 ^ (K + 2) := by field_simp
  set X : ℝ := (((K + 2 : ℕ) : ℝ)) ^ c with hX
  have hX0 : 0 ≤ X := by positivity
  rw [show (2:ℝ) ^ (K + 2) = 4 * 2 ^ K by ring] at h4
  have h5r : 4 * (C : ℝ) * X ≤ 4 * 2 ^ K := by nlinarith
  have h5 : ((4 * (C * (K + 2) ^ c) : ℕ) : ℝ) ≤ ((4 * 2 ^ K : ℕ) : ℝ) := by
    have e1 : ((4 * (C * (K + 2) ^ c) : ℕ) : ℝ) = 4 * (C : ℝ) * X := by
      rw [hX]; push_cast; ring
    rw [e1]; push_cast; exact h5r
  have h6 : 4 * (C * (K + 2) ^ c) ≤ 4 * 2 ^ K := by exact_mod_cast h5
  omega

theorem main_H2 : ∀ L d : ℕ, 0 < d → 2 ≤ L →
    ∃ M : ℕ, ∀ N ≥ M,
      d * (L + 1) * ((Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization 2 < ((a + L).descFactorial L).factorization 2)).card < N := by
  intro L d hd hL
  set E := d * (L + 1) with hE
  set T := 4 * E * L with hT
  set Q := 2 ^ T with hQdef
  have hQ : 0 < Q := by positivity
  have hTQ : T < Q := Nat.lt_two_pow_self
  set c := L + Q with hc
  obtain ⟨K0, hK0⟩ := poly_exp (4 * E) c
  refine ⟨2 ^ K0 * Q + 2 * E * L + Q + 1, fun N hN => ?_⟩
  set bad := (Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization 2 < ((a + L).descFactorial L).factorization 2)
  have hsub : bad ⊆ (range N).filter (fun a => Q ≤ a % Q + L) ∪
      (range N).filter (fun a => s2 (a / Q) < c) := by
    intro a ha
    simp only [bad, mem_filter, mem_range] at ha
    simp only [mem_union, mem_filter, mem_range]
    by_contra hcon
    push Not at hcon
    exact good L T a (by have := hcon.1 ha.1; omega) (hcon.2 ha.1) ha.2
  set H := N / Q + 1 with hH
  set g := ((range H).filter (fun h => s2 h < c)).card with hg
  have hbad : bad.card ≤ H * L + g * Q := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    exact add_le_add (count1 N Q L hQ) (count2 N Q c hQ)
  -- K = log H is large
  have hNQ : 2 ^ K0 ≤ N / Q := by
    rw [Nat.le_div_iff_mul_le hQ]; omega
  have hlog : K0 ≤ Nat.log 2 H :=
    Nat.le_log_of_pow_le (by norm_num) (hNQ.trans (Nat.le_succ _))
  have hgH : 4 * E * g ≤ H := by
    have h1 := cntH H c
    have h2 := hK0 (Nat.log 2 H) hlog
    have h3 : 2 ^ Nat.log 2 H ≤ H := Nat.pow_log_le_self 2 (by rw [hH]; exact Nat.succ_ne_zero _)
    calc 4 * E * g ≤ 4 * E * (Nat.log 2 H + 2) ^ c := Nat.mul_le_mul_left _ h1
      _ ≤ _ := h2.trans h3
  have hQN : Q * (N / Q) ≤ N := Nat.mul_div_le N Q
  have hEL : 4 * E * L ≤ Q := hTQ.le
  -- combine: 4 E bad ≤ 4 E L H + 4 E g Q ≤ ...
  have k1 : 4 * E * L * (N / Q) ≤ N :=
    (Nat.mul_le_mul_right _ hEL).trans hQN
  have k2 : 4 * E * g * Q ≤ H * Q := Nat.mul_le_mul_right _ hgH
  have k3 : 4 * (E * bad.card) ≤ 4 * E * L * (N / Q) + 4 * E * L + 4 * E * g * Q := by
    have := Nat.mul_le_mul_left (4 * E) hbad
    rw [hH] at this
    nlinarith
  have k4 : H * Q = Q * (N / Q) + Q := by rw [hH]; ring
  show E * bad.card < N
  omega
end OMAW5Dyadic

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H2_R1.H2 :=
  OMAW5Dyadic.main_H2
