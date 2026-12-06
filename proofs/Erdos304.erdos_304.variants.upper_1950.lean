import FormalConjectures.ErdosProblems.«304»

section
open Filter Real Finset Erdos304

private lemma rp : ∀ n x, x ≤ (n + 1).factorial → ∃ S : Finset ℕ, #S ≤ n + 1 ∧ (∀ d ∈ S, 0 < d ∧ d ∣ (n + 1).factorial) ∧ ∑ d ∈ S, d = x
  | 0, x, hx => by
    simp only [zero_add, Nat.factorial_one] at hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp, by simp⟩
  | n + 1, x, hx => by
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    obtain ⟨S, hcard, hS, hsum⟩ := rp n (x / (n + 2)) (Nat.div_le_of_le_mul (hfac ▸ hx))
    have hinj : Function.Injective (· * (n + 2)) := fun _ _ h => by simpa using h
    set T := S.image (· * (n + 2)) with hT; have hTcard : #T = #S := card_image_of_injective _ hinj
    have hTm e (he : e ∈ T) : 0 < e ∧ e ∣ (n + 2).factorial ∧ n + 2 ≤ e := by
      obtain ⟨d, hd, rfl⟩ := mem_image.1 he; obtain ⟨hd0, hdd⟩ := hS d hd
      exact ⟨by positivity, by rw [hfac, mul_comm d]; exact Nat.mul_dvd_mul_left _ hdd, by nlinarith⟩
    have hTsum : ∑ e ∈ T, e = (x / (n + 2)) * (n + 2) := by rw [hT, sum_image fun _ _ _ _ h => hinj h, ← sum_mul, hsum]
    have hdm := Nat.div_add_mod x (n + 2); have hr : x % (n + 2) < n + 2 := Nat.mod_lt _ (by omega)
    by_cases h0 : x % (n + 2) = 0
    · exact ⟨T, by omega, fun e he => ⟨(hTm e he).1, (hTm e he).2.1⟩, by rw [hTsum]; rw [h0] at hdm; linarith⟩
    · have hnot : x % (n + 2) ∉ T := fun h => by have := (hTm _ h).2.2; omega
      refine ⟨insert (x % (n + 2)) T, by rw [card_insert_of_notMem hnot]; omega, fun e he => ?_, by rw [sum_insert hnot, hTsum]; linarith⟩
      exact (mem_insert.1 he).elim (fun h => h ▸ ⟨Nat.pos_of_ne_zero h0, Nat.dvd_factorial (Nat.pos_of_ne_zero h0) (by omega)⟩) fun he => ⟨(hTm e he).1, (hTm e he).2.1⟩

private lemma key (a b m : ℕ) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ (m + 1).factorial) : smallestCollection a b ≤ 2 * (m + 1) := by
  let M := (m + 1).factorial; have hMpos : 0 < M := Nat.factorial_pos _; have hbpos : 0 < b := by omega
  set q := a * M / b with hqdef; set r := a * M % b
  have hdm : b * q + r = a * M := Nat.div_add_mod (a * M) b; have hr : r < b := Nat.mod_lt _ hbpos
  have hqM : q < M := (Nat.div_lt_iff_lt_mul hbpos).2 (by rw [mul_comm M b]; exact Nat.mul_lt_mul_of_pos_right hab hMpos)
  obtain ⟨S1, hc1, hS1, hs1⟩ := rp m q hqM.le; obtain ⟨S2, hc2, hS2, hs2⟩ := rp m r (by omega)
  have hle1 d (hd : d ∈ S1) : d ≤ q := by rw [← hs1]; exact single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
  have hle2 e (he : e ∈ S2) : e ≤ r := by rw [← hs2]; exact single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) he
  set T1 := S1.image (M / ·) with hT1; set T2 := S2.image (b * M / ·) with hT2
  have hinj1 : Set.InjOn (M / ·) S1 := fun u hu v hv h => by dsimp only at h; rw [← Nat.div_div_self (hS1 u hu).2 hMpos.ne', h, Nat.div_div_self (hS1 v hv).2 hMpos.ne']
  have hinj2 : Set.InjOn (b * M / ·) S2 := fun u hu v hv h => by
    dsimp only at h; rw [← Nat.div_div_self (Dvd.dvd.mul_left (hS2 u hu).2 b) (by positivity), h, Nat.div_div_self (Dvd.dvd.mul_left (hS2 v hv).2 b) (by positivity)]
  have hT1m y (hy : y ∈ T1) : 1 < y ∧ y ≤ M := by
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hy; obtain ⟨hd0, k, hk⟩ := hS1 d hd; have := hle1 d hd
    refine ⟨?_, Nat.div_le_self _ _⟩; rw [show M = d * k from hk, Nat.mul_div_cancel_left _ hd0]
    rcases Nat.lt_or_ge 1 k with h | h
    · exact h
    · interval_cases k <;> (simp at hk; omega)
  have hT2m y (hy : y ∈ T2) : M < y := by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hy; obtain ⟨he0, k, hk⟩ := hS2 e he; have := hle2 e he
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk; omega
    rw [show M = e * k from hk, show b * (e * k) = e * (b * k) by ring, Nat.mul_div_cancel_left _ he0]; nlinarith
  have hdisj : Disjoint T1 T2 := disjoint_left.2 fun y h1 h2 => by have := (hT1m y h1).2; have := hT2m y h2; omega
  have hmem : #(T1 ∪ T2) ∈ unitFractionExpressible a b := by
    refine ⟨T1 ∪ T2, rfl, fun y hy => (mem_union.1 hy).elim (fun h => (hT1m y h).1) fun h => by have := hT2m y h; omega, ?_⟩
    rw [sum_union hdisj, hT1, hT2, sum_image hinj1, sum_image hinj2]
    have e1 : ∑ d ∈ S1, (((M / d : ℕ) : ℚ))⁻¹ = (q : ℚ) / M := by
      rw [← hs1]; push_cast; rw [sum_div]; exact sum_congr rfl fun d hd => by rw [Nat.cast_div (hS1 d hd).2 (by exact_mod_cast (hS1 d hd).1.ne'), inv_div]
    have e2 : ∑ e ∈ S2, (((b * M / e : ℕ) : ℚ))⁻¹ = (r : ℚ) / (b * M) := by
      rw [← hs2]; push_cast; rw [sum_div]; exact sum_congr rfl fun e he => by rw [Nat.cast_div (Dvd.dvd.mul_left (hS2 e he).2 b) (by exact_mod_cast (hS2 e he).1.ne'), inv_div]; push_cast; rfl
    rw [e1, e2]; have hdmQ : (b : ℚ) * q + r = a * M := by exact_mod_cast hdm
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hbpos.ne'
    have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
    field_simp; linear_combination (-1 : ℚ) * hdmQ
  exact (Nat.sInf_le hmem).trans ((card_union_le _ _).trans (by have : #T1 ≤ #S1 := card_image_le; have : #T2 ≤ #S2 := card_image_le; omega))

private lemma lfg (n : ℕ) : (n : ℝ) * log n - n ≤ log n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hl := log_le_log (by positivity) ((div_le_iff₀ hf).1 (pow_div_factorial_le_exp (n : ℝ) (by positivity) n))
  rw [log_pow, log_mul (exp_pos _).ne' hf.ne', log_exp] at hl; linarith

theorem OMA.solution : type_of% @Erdos304.erdos_304.variants.upper_1950 := Asymptotics.IsBigO.of_bound 8 <| by
  filter_upwards [(tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 6] with b hL
  dsimp only [Function.comp_apply] at hL
  set ℓ := log b with hℓ; set L := log ℓ; have hℓ0 : 0 ≤ ℓ := log_natCast_nonneg b
  have hℓ1 : 1 < ℓ := by by_contra! h; have : L ≤ 0 := log_nonpos hℓ0 h; linarith
  have hLpos : 0 < L := by linarith
  have hℓL : L ≤ ℓ := by linarith [log_le_sub_one_of_pos (by linarith : 0 < ℓ)]
  have hlogL : log L ≤ L / 2 := by have h1 := log_le_sub_one_of_pos (by linarith : 0 < L / 2); rw [log_div hLpos.ne' (by norm_num)] at h1; linarith [log_two_lt_d9]
  set x := 3 * ℓ / L with hxdef; have hx3 : 3 ≤ x := (le_div_iff₀ hLpos).2 (by linarith)
  have hlogx : log x = log 3 + L - log L := by rw [hxdef, log_div (by positivity) hLpos.ne', log_mul (by norm_num) (by linarith)]
  have hx1 : L / 3 ≤ log x - 1 := by rw [hlogx]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  set n := ⌈x⌉₊; have hxn : x ≤ n := Nat.le_ceil x; have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hℓn : ℓ ≤ log n.factorial := by
    have := lfg n; have := mul_le_mul hxn (by linarith [log_le_log (by linarith) hxn] : log x - 1 ≤ log n - 1) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hx1 (by linarith : 0 ≤ x); have : x * (L / 3) = ℓ := by rw [hxdef]; field_simp
    nlinarith
  have hbpos : (0 : ℝ) < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · simp [hℓ] at hℓ1; linarith
    · exact_mod_cast h
  have hbn : b ≤ n.factorial := by exact_mod_cast (log_le_log_iff hbpos (by exact_mod_cast Nat.factorial_pos n)).1 hℓn
  have hto : smallestCollectionTo b ≤ 2 * n := csSup_le' fun _ ⟨a, ha, h⟩ => by
    subst h; have := key a b (n - 1) (mem_Ico.1 ha).1 (mem_Ico.1 ha).2 (by rwa [Nat.sub_add_cancel hn1]); rwa [Nat.sub_add_cancel hn1] at this
  have hto' : (smallestCollectionTo b : ℝ) ≤ 2 * n := by exact_mod_cast hto
  rw [Real.norm_natCast, norm_of_nonneg (div_nonneg hℓ0 hLpos.le), show ℓ / L = x / 3 by rw [hxdef]; ring]; linarith

end
