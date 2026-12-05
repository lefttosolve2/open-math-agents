import OMAReductions.R_wpc_one_way_functions_R1_H2_R1

namespace RsaRoot

def force (x : ℕ) (k : ℕ → ℕ) : ℕ := Nat.casesOn x (k 0) (fun n => k (n + 1))

lemma force_eq (x : ℕ) (k : ℕ → ℕ) : force x k = k x := by
  cases x <;> rfl

def pm (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => force (pm m f (e / 2)) (fun h =>
      if e % 2 = 0 then h * h % m else h * h % m * 2 % m)

lemma pm_spec (m : ℕ) : ∀ f e, e < 2 ^ f → pm m f e % m = 2 ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ f ih =>
    intro e he
    have h2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    have hh : pm m f (e / 2) ≡ 2 ^ (e / 2) [MOD m] := ih _ h2
    have hsq : pm m f (e / 2) * pm m f (e / 2) ≡ 2 ^ (e / 2 + e / 2) [MOD m] := by
      rw [pow_add]
      exact hh.mul hh
    show force _ _ % m = _
    rw [force_eq]
    split_ifs with h
    · have he2 : e / 2 + e / 2 = e := by omega
      rw [he2] at hsq
      rw [Nat.mod_mod]
      exact hsq
    · have he2 : e / 2 + e / 2 + 1 = e := by omega
      have := ((Nat.mod_modEq _ m).trans hsq).mul_right 2
      rw [← pow_succ, he2] at this
      rw [Nat.mod_mod]
      exact this

lemma three_le (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) : 2 < n := by omega

lemma split_N (N : ℕ) (hbig : 2 < N) (hNodd : N % 2 = 1) (hlt : N < 2 ^ 2048)
    (hg : Nat.gcd (pm N 2048 N % N + N - 2) N = 1) :
    ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a.Coprime b ∧ a * b = N := by
  have hN1 : N ≠ 1 := by omega
  have hN : N ≠ 0 := by omega
  set p := N.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hN1
  have hpN : p ∣ N := Nat.minFac_dvd N
  set a := p ^ N.factorization p with ha
  set b := N / a with hb
  have hab : a * b = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hk : N.factorization p ≠ 0 :=
    (hp.factorization_pos_of_dvd hN hpN).ne'
  have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hN).pow_left _
  have hodd : Odd N := Nat.odd_iff.mpr hNodd
  have hoa : Odd a := Odd.of_dvd_nat hodd ⟨b, hab.symm⟩
  have hob : Odd b := Odd.of_dvd_nat hodd ⟨a, by rw [mul_comm]; exact hab.symm⟩
  have ha1 : a ≠ 1 := by
    intro h
    have := Nat.one_lt_pow hk hp.one_lt
    omega
  have hb1 : b ≠ 1 := by
    intro h
    rw [h, mul_one] at hab
    have h2 : 2 ≤ 2 ^ N := Nat.le_self_pow hN 2
    have hpdv : p ∣ 2 ^ N - 2 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2, Nat.cast_pow, sub_eq_zero]
      conv_lhs => rw [← hab, ha]
      exact ZMod.pow_card_pow _
    have hmod : pm N 2048 N % N = 2 ^ N % N := pm_spec N 2048 N hlt
    have hpdv2 : p ∣ pm N 2048 N % N + N - 2 := by
      rw [hmod]
      have e : 2 ^ N % N + N * (2 ^ N / N) = 2 ^ N := Nat.mod_add_div _ _
      have h3 : p ∣ N * (2 ^ N / N) := Dvd.dvd.mul_right hpN _
      have h4 : 2 ^ N % N + N - 2 = (2 ^ N - 2) + N - N * (2 ^ N / N) := by
        have := hbig
        omega
      rw [h4]
      exact Nat.dvd_sub (Nat.dvd_add hpdv hpN) h3
    have := Nat.dvd_gcd hpdv2 hpN
    rw [hg] at this
    exact hp.not_dvd_one this
  have ha2 : a ≠ 2 := by
    intro h
    rw [h] at hoa
    exact (Nat.not_odd_iff_even.mpr even_two) hoa
  have hb2 : b ≠ 2 := by
    intro h
    rw [h] at hob
    exact (Nat.not_odd_iff_even.mpr even_two) hob
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at hab
    exact hN hab.symm
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hab
    exact hN hab.symm
  exact ⟨a, b, three_le a ha0 ha1 ha2, three_le b hb0 hb1 hb2, hcop, hab⟩

lemma not_dvd_two_mul {a x : ℕ} (ha : 2 < a) (hodd : Odd a) (hx : x.Coprime a) : ¬ a ∣ x + x := by
  intro h
  rw [← two_mul] at h
  have h2 : a.Coprime 2 := Nat.coprime_two_right.mpr hodd
  have : a ∣ x := h2.dvd_of_dvd_mul_left h
  have := Nat.eq_one_of_dvd_coprimes hx this dvd_rfl
  omega

lemma partner (N : ℕ) (hbig : 2 < N) (hNodd : N % 2 = 1) (hlt : N < 2 ^ 2048)
    (hg : Nat.gcd (pm N 2048 N % N + N - 2) N = 1) (x : ℕ) (hx : x.Coprime N) :
    ∃ r, r < N ∧ r * r % N = x * x % N ∧ r % N ≠ x % N ∧ (r % N + x % N) % N ≠ 0 := by
  obtain ⟨a, b, ha, hb, hcop, hab⟩ := split_N N hbig hNodd hlt hg
  have hodd : Odd N := Nat.odd_iff.mpr hNodd
  have hoa : Odd a := Odd.of_dvd_nat hodd ⟨b, hab.symm⟩
  have hob : Odd b := Odd.of_dvd_nat hodd ⟨a, by rw [mul_comm]; exact hab.symm⟩
  have hxa : x.Coprime a := Nat.Coprime.coprime_dvd_right ⟨b, hab.symm⟩ hx
  have hxb : x.Coprime b := Nat.Coprime.coprime_dvd_right ⟨a, by rw [mul_comm]; exact hab.symm⟩ hx
  obtain ⟨e, hea, heb⟩ := Nat.chineseRemainder hcop 1 (b - 1)
  have hN : 0 < N := by omega
  refine ⟨e * x % N, Nat.mod_lt _ hN, ?_, ?_, ?_⟩
  · have h1 : e * e ≡ 1 [MOD a] := by simpa using hea.mul hea
    have h2 : e * e ≡ 1 [MOD b] := by
      refine (heb.mul heb).trans ?_
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b),
        ZMod.natCast_self]
      simp
    have h3 : e * e ≡ 1 [MOD N] := by
      rw [← hab]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    have h4 : (e * x % N) * (e * x % N) ≡ x * x [MOD N] := by
      refine ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).trans ?_
      have : e * x * (e * x) = (e * e) * (x * x) := by ring
      rw [this]
      simpa using h3.mul_right (x * x)
    exact h4
  · intro h
    rw [Nat.mod_mod] at h
    have h1 : e * x ≡ x [MOD b] := Nat.ModEq.of_dvd ⟨a, by rw [mul_comm]; exact hab.symm⟩ h
    have h2 : e * x ≡ (b - 1) * x [MOD b] := heb.mul_right x
    have h3 : (b - 1) * x ≡ x [MOD b] := h2.symm.trans h1
    have h4 := h3.add_right x
    have h5 : (b - 1) * x + x = b * x := by
      have hb1 : b - 1 + 1 = b := by omega
      calc (b - 1) * x + x = (b - 1 + 1) * x := by ring
        _ = b * x := by rw [hb1]
    rw [h5] at h4
    have h6 : b ∣ x + x := Nat.modEq_zero_iff_dvd.mp
      (h4.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right b x)))
    exact not_dvd_two_mul hb hob hxb h6
  · intro h
    rw [Nat.mod_mod, ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero] at h
    have h1 : a ∣ e * x + x := dvd_trans ⟨b, hab.symm⟩ h
    have h2 : e * x ≡ x [MOD a] := by simpa using hea.mul_right x
    have h3 : x + x ≡ 0 [MOD a] :=
      (h2.symm.add_right x).trans (Nat.modEq_zero_iff_dvd.mpr h1)
    exact not_dvd_two_mul ha hoa hxa (Nat.modEq_zero_iff_dvd.mp h3)

def N0 : ℕ := 25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357

set_option maxRecDepth 100000 in
lemma N0_big : 2 < N0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma N0_lt : N0 < 2 ^ 2048 := by decide +kernel

set_option maxRecDepth 100000 in
lemma N0_odd : N0 % 2 = 1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma N0_gcd : Nat.gcd (pm N0 2048 N0 % N0 + N0 - 2) N0 = 1 := by decide +kernel

def val (l : List Bool) : ℕ :=
  l.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0

lemma val_rev (l : List ℕ) (h : ∀ d ∈ l, d < 2) :
    val (l.reverse.map (fun d => d == 1)) = Nat.ofDigits 2 l := by
  induction l with
  | nil => rfl
  | cons d t ih =>
    have hd : d < 2 := h d (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold val at ht ⊢
    rw [List.reverse_cons, List.map_append, List.foldl_append, ht, Nat.ofDigits_cons]
    interval_cases d <;> simp [add_comm]

lemma val_bits (r : ℕ) : val ((Nat.digits 2 r).reverse.map (fun d => d == 1)) = r := by
  rw [val_rev _ (fun d hd => Nat.digits_lt_base (by norm_num) hd), Nat.ofDigits_digits]

end RsaRoot

theorem OMA.solution : OMA.R_wpc_one_way_functions_R1_H2_R1.H2 := by
  refine ⟨RsaRoot.N0, rfl, ?_⟩
  intro x m hm
  obtain ⟨_, _, hg⟩ := hm
  obtain ⟨r, hr, hsq, hne, hsum⟩ := RsaRoot.partner RsaRoot.N0 RsaRoot.N0_big RsaRoot.N0_odd RsaRoot.N0_lt
    RsaRoot.N0_gcd (m x) hg
  have hv : m ((Nat.digits 2 r).reverse.map (fun d => d == 1)) = r := RsaRoot.val_bits r
  refine ⟨(Nat.digits 2 r).reverse.map (fun d => d == 1), ?_, ?_, ?_⟩
  · simp only [hv, hsq]
  · rw [hv]; exact hne
  · rw [hv]; exact hsum
