import OMAStatements.S_mo_338246
open Filter OMA.S_mo_338246
private def Shape (f : ℕ → ℕ) : Prop :=
  (∃ a b : ℕ, ∀ᶠ n in atTop, f n = a*n+b) ∨ (∀ᶠ n in atTop, n^2 ≤ f n)
private lemma exp_bound : ∀ n : ℕ, 4 ≤ n → n^2 ≤ 2^n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_left n hn]
private lemma shape_add {f g : ℕ → ℕ} (hf : Shape f) (hg : Shape g) : Shape (fun n => f n + g n) := by
  rcases hf with ⟨a,b,hf⟩ | hf <;> rcases hg with ⟨c,d,hg⟩ | hg
  · left; refine ⟨a+c,b+d,?_⟩; filter_upwards [hf,hg] with n hn hm; simp only [hn,hm]; ring
  · right; filter_upwards [hg] with n hn; omega
  · right; filter_upwards [hf] with n hn; omega
  · right; filter_upwards [hf] with n hn; omega
private lemma aff_le (a b n : ℕ) (h : a ≠ 0) : n ≤ a*n+b := (Nat.le_mul_of_pos_left n (by omega : 0<a)).trans (by omega)
private lemma aff_pos (a b n : ℕ) (h : ¬(a=0 ∧ b=0)) (hn : 1 ≤ n) : 0<a*n+b := by
  by_cases ha : a=0
  · simp_all; omega
  · have := aff_le a b n ha; omega
private lemma shape_mul {f g : ℕ → ℕ} (hf : Shape f) (hg : Shape g) : Shape (fun n => f n * g n) := by
  rcases hf with ⟨a,b,hf⟩ | hf <;> rcases hg with ⟨c,d,hg⟩ | hg
  · by_cases ha : a=0
    · left; refine ⟨b*c,b*d,?_⟩; filter_upwards [hf,hg] with n hn hm; simp only [hn,hm,ha]; ring
    · by_cases hc : c=0
      · left; refine ⟨a*d,b*d,?_⟩; filter_upwards [hf,hg] with n hn hm; simp only [hn,hm,hc]; ring
      · right; filter_upwards [hf,hg] with n hn hm; rw [hn,hm]; simpa [pow_two] using Nat.mul_le_mul (aff_le a b n ha) (aff_le c d n hc)
  · by_cases h : a=0 ∧ b=0
    · left; refine ⟨0,0,?_⟩; filter_upwards [hf] with n hn; simp [hn,h.1,h.2]
    · right; filter_upwards [hf,hg,eventually_ge_atTop 1] with n hn hm hnn
      rw [hn]; exact hm.trans (Nat.le_mul_of_pos_left _ (aff_pos a b n h hnn))
  · by_cases h : c=0 ∧ d=0
    · left; refine ⟨0,0,?_⟩; filter_upwards [hg] with n hn; simp [hn,h.1,h.2]
    · right; filter_upwards [hf,hg,eventually_ge_atTop 1] with n hn hm hnn
      rw [hm]; exact hn.trans (Nat.le_mul_of_pos_right _ (aff_pos c d n h hnn))
  · right; filter_upwards [hf,hg,eventually_ge_atTop 1] with n hn hm hnn
    have hh : 0 < n^2 := by positivity
    exact hn.trans (Nat.le_mul_of_pos_right _ (by omega))
private lemma shape_pow {f g : ℕ → ℕ} (hf : Shape f) (hg : Shape g) : Shape (fun n => f n ^ g n) := by
  have split (h : ℕ → ℕ) (hh : Shape h) : (∃ c, ∀ᶠ n in atTop, h n=c) ∨ (∀ᶠ n in atTop, n ≤ h n) := by
    rcases hh with ⟨a,b,hh⟩ | hh
    · by_cases ha : a=0
      · left; exact ⟨b, by simpa [ha] using hh⟩
      · right; filter_upwards [hh] with n hn; rw [hn]; exact aff_le a b n ha
    · right; filter_upwards [hh,eventually_ge_atTop 1] with n hn hm; nlinarith [Nat.mul_le_mul_left n hm]
  rcases split g hg with ⟨c,hc⟩ | hc
  · rcases c with _ | c
    · left; exact ⟨0,1, by filter_upwards [hc] with n hn; simp [hn]⟩
    rcases c with _ | c
    · rcases hf with ⟨a,b,h⟩ | h
      · left; refine ⟨a,b,?_⟩; filter_upwards [hc,h] with n hn hm; simp [hn,hm]
      · right; filter_upwards [hc,h] with n hn hm; simpa [hn] using hm
    · rcases hf with ⟨a,b,ha⟩ | ha
      · by_cases hz : a=0
        · left; refine ⟨0,b^(c+2),?_⟩; filter_upwards [ha,hc] with n hn hm; simp [hn,hm,hz, Nat.add_assoc]
        · right; filter_upwards [ha,hc,eventually_ge_atTop 1] with n hn hm hnn
          have hnf : n ≤ f n := by rw [hn]; exact aff_le a b n hz
          calc n^2 ≤ (f n)^2 := Nat.pow_le_pow_left hnf 2
               _ ≤ f n ^ g n := Nat.pow_le_pow_right (by omega) (by omega)
      · right; filter_upwards [ha,hc] with n hn hm
        exact hn.trans (Nat.le_self_pow (by omega) _)
  · rcases split f hf with ⟨b,hb⟩ | hb
    · rcases b with _ | b
      · left; refine ⟨0,0,?_⟩; filter_upwards [hb,hc,eventually_ge_atTop 1] with n hn hm hnn; simp [hn, Nat.zero_pow (by omega : 0 < g n)]
      rcases b with _ | b
      · left; refine ⟨0,1,?_⟩; filter_upwards [hb] with n hn; simp [hn]
      · right; filter_upwards [hb,hc,eventually_ge_atTop 4] with n hn hm hnn
        calc n^2 ≤ 2^n := exp_bound n hnn
             _ ≤ (f n)^n := Nat.pow_le_pow_left (by omega) n
             _ ≤ (f n)^(g n) := Nat.pow_le_pow_right (by omega) hm
    · right; filter_upwards [hb,hc,eventually_ge_atTop 2] with n hn hm hnn
      calc n^2 ≤ (f n)^2 := Nat.pow_le_pow_left hn 2
           _ ≤ (f n)^(g n) := Nat.pow_le_pow_right (by omega) (by omega)
private lemma expr_shape (e : Expr) : Shape e.eval := by
  induction e with
  | zero => exact Or.inl ⟨0,0, by simp [Expr.eval]⟩
  | one => exact Or.inl ⟨0,1, by simp [Expr.eval]⟩
  | input => exact Or.inl ⟨1,0, by simp [Expr.eval]⟩
  | add a b ha hb => exact shape_add ha hb
  | mul a b ha hb => exact shape_mul ha hb
  | pow a b ha hb => exact shape_pow ha hb

theorem OMA.solution : type_of% @OMA.S_mo_338246.main := by
  rintro ⟨e,extras,hex,he⟩
  have hp : ∀ p : Nat.Primes, ∃ n, e.eval n = p := by
    intro p; have : (p : ℕ) ∈ Set.range e.eval := by rw [he]; exact Or.inl p.property
    exact this
  rcases expr_shape e with ⟨a,b,hab⟩ | hbig
  · obtain ⟨N,hN⟩ := eventually_atTop.1 hab
    obtain ⟨B,hB⟩ := hex.bddAbove
    by_cases ha : a=0
    · have hbound : ∃ M, ∀ n, e.eval n ≤ M := by
        obtain ⟨M,hM⟩ := ((Finset.range N).image e.eval).finite_toSet.bddAbove
        refine ⟨max M b, fun n => ?_⟩
        by_cases hn : n < N
        · exact (hM (by simp; exact ⟨n,hn,rfl⟩)).trans (le_max_left _ _)
        · rw [hN n (by omega),ha]; simp
      obtain ⟨M,hM⟩ := hbound
      obtain ⟨p,hpM,hprime⟩ := Nat.exists_infinite_primes (M+1)
      obtain ⟨n,hn⟩ := hp ⟨p,hprime⟩
      change e.eval n = p at hn
      have := hM n; omega
    · let p := a*(N+2)+b
      let k := B+N+2
      let n := N+2+p*k
      have hp2 : 2 ≤ p := (show 2 ≤ N+2 by omega).trans (aff_le _ _ _ ha)
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hn : N ≤ n := by dsimp [n]; omega
      have hv : e.eval n = p*(1+a*k) := by rw [hN n hn]; dsimp [n,p]; ring
      have hka : k ≤ a*k := Nat.le_mul_of_pos_left _ (by omega)
      have hnprime : ¬ (e.eval n).Prime := by rw [hv]; apply Nat.not_prime_mul <;> omega
      have hmem : e.eval n ∈ extras := by
        have hh : e.eval n ∈ Set.range e.eval := ⟨n,rfl⟩
        rw [he] at hh; exact hh.resolve_left hnprime
      have hbnd : e.eval n ≤ B := hB hmem
      rw [hv] at hbnd
      have hz : 1+a*k ≤ p*(1+a*k) := Nat.le_mul_of_pos_left _ (by omega)
      have : B < k := by dsimp [k]; omega
      omega
  · have hs : Summable (fun n => 1 / (e.eval n : ℝ)) := by
      obtain ⟨N,hN⟩ := eventually_atTop.1 hbig
      apply (summable_nat_add_iff (N+1)).1
      apply Summable.of_nonneg_of_le (fun n => by positivity) _
        (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).comp_injective (show Function.Injective (fun n : ℕ => n+(N+1)) from by intro x y h; exact Nat.add_right_cancel h))
      intro n
      change 1 / (e.eval (n+(N+1)) : ℝ) ≤ 1 / ((n+(N+1) : ℕ) : ℝ)^2
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hN (n+(N+1)) (by omega)
    choose f hf using hp
    have hi : Function.Injective f := by
      intro p q h; apply Subtype.ext
      exact (hf p).symm.trans ((congrArg e.eval h).trans (hf q))
    apply Nat.Primes.not_summable_one_div
    simpa only [Function.comp_def,hf] using hs.comp_injective hi
