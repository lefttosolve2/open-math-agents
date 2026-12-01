import OMAStatements.S_oeis_a386671

namespace OMA.A386671
open OMA.S_oeis_a386671

/-- Basic facts about a segment: the length is odd, nonzero, and no prime factor of the length
divides either leg. -/
lemma seg_parity {k : ℕ} {v : ℤ × ℤ} (hv : IsSeg k v) :
    Odd (v.1 + v.2) ∧ Odd (k : ℤ) := by
  obtain ⟨h, h1, h2, hg⟩ := hv
  have hnot_both_even : ¬ (Even v.1 ∧ Even v.2) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have h2a : (2 : ℤ) ∣ v.1 := ⟨x, by omega⟩
    have h2b : (2 : ℤ) ∣ v.2 := ⟨y, by omega⟩
    have := Int.dvd_gcd h2a h2b
    rw [hg] at this
    norm_num at this
  have hsq_even : ∀ x : ℤ, Even x → x ^ 2 % 4 = 0 := by
    rintro x ⟨y, rfl⟩
    have : (y + y) ^ 2 = 4 * (y * y) := by ring
    rw [this]; simp
  have hnot_both_odd : ¬ (Odd v.1 ∧ Odd v.2) := by
    rintro ⟨ho1, ho2⟩
    have e1 := Int.sq_mod_four_eq_one_of_odd ho1
    have e2 := Int.sq_mod_four_eq_one_of_odd ho2
    rcases Int.even_or_odd (k : ℤ) with hk | hk
    · have := hsq_even _ hk; omega
    · have := Int.sq_mod_four_eq_one_of_odd hk; omega
  have hsum : Odd (v.1 + v.2) := by
    rcases Int.even_or_odd v.1 with ha | ha <;> rcases Int.even_or_odd v.2 with hb | hb
    · exact absurd ⟨ha, hb⟩ hnot_both_even
    · exact Even.add_odd ha hb
    · exact Odd.add_even ha hb
    · exact absurd ⟨ha, hb⟩ hnot_both_odd
  refine ⟨hsum, ?_⟩
  rcases Int.even_or_odd (k : ℤ) with hk | hk
  · exfalso
    have hk4 := hsq_even _ hk
    rcases Int.even_or_odd v.1 with ha | ha <;> rcases Int.even_or_odd v.2 with hb | hb
    · exact hnot_both_even ⟨ha, hb⟩
    · have := hsq_even _ ha; have := Int.sq_mod_four_eq_one_of_odd hb; omega
    · have := Int.sq_mod_four_eq_one_of_odd ha; have := hsq_even _ hb; omega
    · exact hnot_both_odd ⟨ha, hb⟩
  · exact hk

lemma seg_prime_not_dvd {k : ℕ} {v : ℤ × ℤ} (hv : IsSeg k v) {p : ℕ} (hp : p.Prime)
    (hpk : p ∣ k) : ¬ (p : ℤ) ∣ v.1 ∧ ¬ (p : ℤ) ∣ v.2 := by
  obtain ⟨h, h1, h2, hg⟩ := hv
  have hpk' : (p : ℤ) ∣ (k : ℤ) ^ 2 := dvd_pow (Int.natCast_dvd_natCast.2 hpk) two_ne_zero
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have key : (p : ℤ) ∣ v.1 → (p : ℤ) ∣ v.2 → False := by
    intro ha hb
    have := Int.dvd_gcd ha hb
    rw [hg] at this
    exact hp.not_dvd_one (by exact_mod_cast this)
  constructor
  · intro ha
    apply key ha
    have : (p : ℤ) ∣ v.2 ^ 2 := by
      have : v.2 ^ 2 = (k : ℤ) ^ 2 - v.1 ^ 2 := by linarith
      rw [this]; exact dvd_sub hpk' (dvd_pow ha two_ne_zero)
    exact hpZ.dvd_of_dvd_pow this
  · intro hb
    refine key ?_ hb
    have : (p : ℤ) ∣ v.1 ^ 2 := by
      have : v.1 ^ 2 = (k : ℤ) ^ 2 - v.2 ^ 2 := by linarith
      rw [this]; exact dvd_sub hpk' (dvd_pow hb two_ne_zero)
    exact hpZ.dvd_of_dvd_pow this

lemma seg_k_pos {k : ℕ} {v : ℤ × ℤ} (hv : IsSeg k v) : 1 < k := by
  obtain ⟨h, h1, h2, hg⟩ := hv
  have a1 : 0 < v.1 ^ 2 := by positivity
  have b1 : 0 < v.2 ^ 2 := by positivity
  have : (1 : ℤ) < (k : ℤ) ^ 2 := by
    have : 1 ≤ v.1 ^ 2 := a1
    have : 1 ≤ v.2 ^ 2 := b1
    linarith
  by_contra hk
  push Not at hk
  interval_cases k <;> norm_num at this

lemma prime_mod_four {k : ℕ} {v : ℤ × ℤ} (hv : IsSeg k v) {p : ℕ} (hp : p.Prime)
    (hpk : p ∣ k) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hnd1, hnd2⟩ := seg_prime_not_dvd hv hp hpk
  have hodd := (seg_parity hv).2
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : (2 : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.2 hpk
    rcases hodd with ⟨m, hm⟩
    omega
  obtain ⟨h, -, -, -⟩ := hv
  have hb : ((v.2 : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hk0 : ((k : ℕ) : ZMod p) = 0 := by
    obtain ⟨m, rfl⟩ := hpk
    push_cast
    simp
  have hcast : ((v.1 : ℤ) : ZMod p) ^ 2 + ((v.2 : ℤ) : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) h
    push_cast at this
    rw [this, hk0]; ring
  have hsq : IsSquare (-1 : ZMod p) := by
    have hs : ((v.1 : ZMod p) * (v.2 : ZMod p)⁻¹) * ((v.1 : ZMod p) * (v.2 : ZMod p)⁻¹) = -1 := by
      field_simp
      linear_combination hcast
    exact ⟨_, hs.symm⟩
  have h3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 hsq
  have := hp.eq_one_or_self_of_dvd 2
  rcases Nat.Prime.eq_two_or_odd hp with h2 | h2
  · exact absurd h2 hp2
  · omega


lemma congr_symm {v w : ℤ × ℤ} (h : Congr v w) : Congr w v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

lemma congr_of_neg {v w : ℤ × ℤ} (h1 : v.1 + w.1 = 0) (h2 : v.2 + w.2 = 0) : Congr v w := by
  left
  constructor
  · rw [show w.1 = -v.1 by linarith, abs_neg]
  · rw [show w.2 = -v.2 by linarith, abs_neg]

lemma even_length_of_odd : ∀ (l : List ℤ), (∀ x ∈ l, Odd x) → (Even l.sum ↔ Even l.length)
  | [], _ => by simp
  | x :: xs, h => by
      have hx : Odd x := h x List.mem_cons_self
      have ih := even_length_of_odd xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rw [List.sum_cons, List.length_cons, Int.even_add, Nat.even_add_one, ← ih]
      have : ¬ Even x := Int.not_even_iff_odd.mpr hx
      tauto

lemma sum_map_fst_add_snd (l : List (ℤ × ℤ)) :
    (l.map (fun v => v.1 + v.2)).sum = (l.map Prod.fst).sum + (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma walk_even {k : ℕ} {l : List (ℤ × ℤ)} (hw : IsWalk k l) : Even l.length := by
  obtain ⟨hne, hseg, hpw, hs1, hs2⟩ := hw
  have hodd : ∀ x ∈ l.map (fun v => v.1 + v.2), Odd x := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact (seg_parity (hseg v hv)).1
  have hsum : (l.map (fun v => v.1 + v.2)).sum = 0 := by
    rw [sum_map_fst_add_snd, hs1, hs2]; simp
  have := (even_length_of_odd _ hodd).1 (by rw [hsum]; exact ⟨0, rfl⟩)
  simpa using this

lemma walk_ne_two {k : ℕ} {l : List (ℤ × ℤ)} (hw : IsWalk k l) : l.length ≠ 2 := by
  intro hlen
  obtain ⟨hne, hseg, hpw, hs1, hs2⟩ := hw
  match l, hlen with
  | [v, w], _ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs1 hs2
    have hpw' := (List.pairwise_cons.1 hpw).1 w (by simp)
    exact hpw' (congr_of_neg hs1 hs2)

lemma four_vectors {a1 b1 a2 b2 a3 b3 a4 b4 K : ℤ} (hK : K ≠ 0)
    (h1 : a1 ^ 2 + b1 ^ 2 = K) (h2 : a2 ^ 2 + b2 ^ 2 = K) (h3 : a3 ^ 2 + b3 ^ 2 = K)
    (h4 : a4 ^ 2 + b4 ^ 2 = K) (hs : a1 + a2 + a3 + a4 = 0) (ht : b1 + b2 + b3 + b4 = 0) :
    (a1 + a2 = 0 ∧ b1 + b2 = 0) ∨ (a1 + a3 = 0 ∧ b1 + b3 = 0) ∨
      (a1 + a4 = 0 ∧ b1 + b4 = 0) := by
  have hn : ∀ a b : ℤ, a ^ 2 + b ^ 2 = K →
      star (⟨a, b⟩ : GaussianInt) * ⟨a, b⟩ = (K : GaussianInt) := by
    intro a b h
    apply Zsqrtd.ext <;> simp <;> nlinarith
  have e1 : star (⟨a1, b1⟩ : GaussianInt) * ⟨a1, b1⟩ = (K : GaussianInt) := hn a1 b1 h1
  have e2 : star (⟨a2, b2⟩ : GaussianInt) * ⟨a2, b2⟩ = (K : GaussianInt) := hn a2 b2 h2
  have e3 : star (⟨a3, b3⟩ : GaussianInt) * ⟨a3, b3⟩ = (K : GaussianInt) := hn a3 b3 h3
  have e4 : star (⟨a4, b4⟩ : GaussianInt) * ⟨a4, b4⟩ = (K : GaussianInt) := hn a4 b4 h4
  have hsum : (⟨a1, b1⟩ : GaussianInt) + ⟨a2, b2⟩ + ⟨a3, b3⟩ + ⟨a4, b4⟩ = 0 := by
    apply Zsqrtd.ext <;> simp <;> linarith
  have hsumc : star (⟨a1, b1⟩ : GaussianInt) + star ⟨a2, b2⟩ + star ⟨a3, b3⟩ +
      star ⟨a4, b4⟩ = 0 := by
    apply Zsqrtd.ext <;> simp <;> linarith
  have key : (K : GaussianInt) * (((⟨a1, b1⟩ : GaussianInt) + ⟨a2, b2⟩) *
      ((⟨a1, b1⟩ : GaussianInt) + ⟨a3, b3⟩) * ((⟨a1, b1⟩ : GaussianInt) + ⟨a4, b4⟩)) = 0 := by
    linear_combination ((K : GaussianInt) * (⟨a1, b1⟩ : GaussianInt) ^ 2) * hsum +
      ((⟨a1, b1⟩ : GaussianInt) * ⟨a2, b2⟩ * ⟨a3, b3⟩ * ⟨a4, b4⟩) * hsumc -
      ((⟨a2, b2⟩ : GaussianInt) * ⟨a3, b3⟩ * ⟨a4, b4⟩) * e1 -
      ((⟨a1, b1⟩ : GaussianInt) * ⟨a3, b3⟩ * ⟨a4, b4⟩) * e2 -
      ((⟨a1, b1⟩ : GaussianInt) * ⟨a2, b2⟩ * ⟨a4, b4⟩) * e3 -
      ((⟨a1, b1⟩ : GaussianInt) * ⟨a2, b2⟩ * ⟨a3, b3⟩) * e4
  have hK' : (K : GaussianInt) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.re h
    simp at this
    exact hK this
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hK'
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left
      have := Zsqrtd.ext_iff.1 h
      simpa using this
    · right; left
      have := Zsqrtd.ext_iff.1 h
      simpa using this
  · right; right
    have := Zsqrtd.ext_iff.1 h
    simpa using this

lemma walk_ne_four {k : ℕ} {l : List (ℤ × ℤ)} (hw : IsWalk k l) : l.length ≠ 4 := by
  intro hlen
  obtain ⟨hne, hseg, hpw, hs1, hs2⟩ := hw
  match l, hlen with
  | [v1, v2, v3, v4], _ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs1 hs2
    have s1 := hseg v1 (by simp)
    have s2 := hseg v2 (by simp)
    have s3 := hseg v3 (by simp)
    have s4 := hseg v4 (by simp)
    have hk := seg_k_pos s1
    have hK : ((k : ℤ) ^ 2) ≠ 0 := by positivity
    have hp1 := (List.pairwise_cons.1 hpw).1
    rcases four_vectors hK s1.1 s2.1 s3.1 s4.1 (by linarith) (by linarith) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hp1 v2 (by simp) (congr_of_neg h1 h2)
    · exact hp1 v3 (by simp) (congr_of_neg h1 h2)
    · exact hp1 v4 (by simp) (congr_of_neg h1 h2)

lemma walk_ge_six {k : ℕ} {l : List (ℤ × ℤ)} (hw : IsWalk k l) : 6 ≤ l.length := by
  have he := walk_even hw
  have h2 := walk_ne_two hw
  have h4 := walk_ne_four hw
  have h0 : l.length ≠ 0 := by
    have := hw.1
    simpa [List.length_eq_zero_iff] using this
  obtain ⟨m, hm⟩ := he
  omega


lemma coprime_of_primes {x K : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ K → False) : IsCoprime x K := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have h1 : (p : ℤ) ∣ x := (Int.natCast_dvd_natCast.2 hpd).trans (Int.gcd_dvd_left x K)
  have h2 : (p : ℤ) ∣ K := (Int.natCast_dvd_natCast.2 hpd).trans (Int.gcd_dvd_right x K)
  exact h p hp h1 h2

lemma key_congr {k : ℕ} {z w : ℤ × ℤ} (hz : IsSeg k z) (hw : IsSeg k w)
    (horient : ∀ p : ℕ, p.Prime → p ∣ k → (p : ℤ) ∣ (z.2 * w.1 - z.1 * w.2)) :
    Congr z w := by
  have hkodd : Odd (k : ℤ) := (seg_parity hz).2
  have hk1 := seg_k_pos hz
  have hpa : ∀ p : ℕ, p.Prime → p ∣ k → ¬ (p : ℤ) ∣ z.1 ∧ ¬ (p : ℤ) ∣ z.2 :=
    fun p hp hpk => seg_prime_not_dvd hz hp hpk
  have hpc : ∀ p : ℕ, p.Prime → p ∣ k → ¬ (p : ℤ) ∣ w.1 ∧ ¬ (p : ℤ) ∣ w.2 :=
    fun p hp hpk => seg_prime_not_dvd hw hp hpk
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨hab, -, -, -⟩ := hz
  obtain ⟨hcd, -, -, -⟩ := hw
  simp only at hab hcd horient hpa hpc ⊢
  have hpk_of : ∀ p : ℕ, (p : ℤ) ∣ (k : ℤ) → p ∣ k := fun p h => Int.natCast_dvd_natCast.1 h
  have hp2 : ∀ p : ℕ, p.Prime → p ∣ k → p ≠ 2 := by
    rintro p hp hpk rfl
    obtain ⟨m, hm⟩ := hkodd
    have : (2 : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.2 hpk
    omega
  have hcop1 : IsCoprime (b * c + a * d) (k : ℤ) := by
    apply coprime_of_primes
    intro p hp h1 h2
    have hpk := hpk_of p h2
    have h3 := horient p hp hpk
    have h4 : (p : ℤ) ∣ 2 * (a * d) := by
      have : 2 * (a * d) = (b * c + a * d) - (b * c - a * d) := by ring
      rw [this]; exact dvd_sub h1 h3
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h4 with h5 | h5
    · have : p ∣ 2 := by exact_mod_cast h5
      exact hp2 p hp hpk ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    · rcases hpZ.dvd_or_dvd h5 with h6 | h6
      · exact (hpa p hp hpk).1 h6
      · exact (hpc p hp hpk).2 h6
  have hcop2 : IsCoprime a (k : ℤ) := by
    apply coprime_of_primes
    intro p hp h1 h2
    exact (hpa p hp (hpk_of p h2)).1 h1
  have hBB : (b * c - a * d) * (b * c + a * d) =
      (k : ℤ) ^ 2 * (b ^ 2 + c ^ 2 - (k : ℤ) ^ 2) := by
    linear_combination (-d ^ 2) * hab + (b ^ 2 - (k : ℤ) ^ 2) * hcd
  have hK2B : (k : ℤ) ^ 2 ∣ (b * c - a * d) :=
    (hcop1.symm.pow_left).dvd_of_dvd_mul_right ⟨_, hBB⟩
  have hA : a * (a * c + b * d) = c * (k : ℤ) ^ 2 - b * (b * c - a * d) := by
    linear_combination c * hab
  have hK2aA : (k : ℤ) ^ 2 ∣ a * (a * c + b * d) := by
    rw [hA]; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hK2B _)
  have hK2A : (k : ℤ) ^ 2 ∣ (a * c + b * d) :=
    (hcop2.symm.pow_left).dvd_of_dvd_mul_left hK2aA
  obtain ⟨x, hx⟩ := hK2A
  obtain ⟨y, hy⟩ := hK2B
  have hK : (k : ℤ) ^ 2 ≠ 0 := by positivity
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have e : (a * c + b * d) ^ 2 + (b * c - a * d) ^ 2 = ((k : ℤ) ^ 2) ^ 2 := by
      have : (a * c + b * d) ^ 2 + (b * c - a * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
        ring
      rw [this, hab, hcd]; ring
    rw [hx, hy] at e
    have : ((k : ℤ) ^ 2) ^ 2 * (x ^ 2 + y ^ 2 - 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hK
    · linarith
  have hc' : c = a * x + b * y := by
    have : (k : ℤ) ^ 2 * (c - (a * x + b * y)) = 0 := by
      linear_combination a * hx + b * hy - c * hab
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hK
    · linarith
  have hd' : d = b * x - a * y := by
    have : (k : ℤ) ^ 2 * (d - (b * x - a * y)) = 0 := by
      linear_combination b * hx - a * hy - d * hab
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hK
    · linarith
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  rw [hc', hd']
  unfold Congr
  interval_cases x <;> interval_cases y <;> simp at hxy ⊢

lemma orient_dichotomy {k : ℕ} {z w : ℤ × ℤ} (hz : IsSeg k z) (hw : IsSeg k w) {p : ℕ}
    (hp : p.Prime) (hpk : p ∣ k) :
    (p : ℤ) ∣ (z.1 * w.2 - z.2 * w.1) ∨ (p : ℤ) ∣ (z.1 * w.2 + z.2 * w.1) := by
  have hprod : (z.1 * w.2 - z.2 * w.1) * (z.1 * w.2 + z.2 * w.1) =
      (k : ℤ) ^ 2 * (w.2 ^ 2 - z.2 ^ 2) := by
    linear_combination (w.2 ^ 2) * hz.1 - (z.2 ^ 2) * hw.1
  have h : (p : ℤ) ∣ (k : ℤ) ^ 2 * (w.2 ^ 2 - z.2 ^ 2) :=
    dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.2 hpk) two_ne_zero) _
  rw [← hprod] at h
  exact (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h

lemma trans_same {p a0 b0 c d c' d' : ℤ} (hp : Prime p) (hb0 : ¬ p ∣ b0)
    (h1 : p ∣ a0 * d - b0 * c) (h2 : p ∣ a0 * d' - b0 * c') : p ∣ c * d' - c' * d := by
  have : p ∣ b0 * (c * d' - c' * d) := by
    have e : b0 * (c * d' - c' * d) = d * (a0 * d' - b0 * c') - d' * (a0 * d - b0 * c) := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  exact (hp.dvd_or_dvd this).resolve_left hb0

lemma trans_opp {p a0 b0 c d c' d' : ℤ} (hp : Prime p) (hb0 : ¬ p ∣ b0)
    (h1 : p ∣ a0 * d + b0 * c) (h2 : p ∣ a0 * d' + b0 * c') : p ∣ c * d' - c' * d := by
  have : p ∣ b0 * (c * d' - c' * d) := by
    have e : b0 * (c * d' - c' * d) = d' * (a0 * d + b0 * c) - d * (a0 * d' + b0 * c') := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  exact (hp.dvd_or_dvd this).resolve_left hb0

lemma trans_mixed {p a0 b0 c d c' d' : ℤ} (hp : Prime p) (hb0 : ¬ p ∣ b0)
    (h1 : p ∣ a0 * d - b0 * c) (h2 : p ∣ a0 * d' + b0 * c') : p ∣ c * d' + c' * d := by
  have : p ∣ b0 * (c * d' + c' * d) := by
    have e : b0 * (c * d' + c' * d) = d * (a0 * d' + b0 * c') - d' * (a0 * d - b0 * c) := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  exact (hp.dvd_or_dvd this).resolve_left hb0

lemma trans_mixed' {p a0 b0 c d c' d' : ℤ} (hp : Prime p) (hb0 : ¬ p ∣ b0)
    (h1 : p ∣ a0 * d + b0 * c) (h2 : p ∣ a0 * d' - b0 * c') : p ∣ c * d' + c' * d := by
  have : p ∣ b0 * (c * d' + c' * d) := by
    have e : b0 * (c * d' + c' * d) = d' * (a0 * d + b0 * c) - d * (a0 * d' - b0 * c') := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  exact (hp.dvd_or_dvd this).resolve_left hb0

lemma seg_conj {k : ℕ} {w : ℤ × ℤ} (hw : IsSeg k w) : IsSeg k (w.1, -w.2) := by
  obtain ⟨h, h1, h2, hg⟩ := hw
  refine ⟨by simpa using h, h1, by simpa using h2, by simpa using hg⟩

lemma congr_conj {v w : ℤ × ℤ} (h : Congr v (w.1, -w.2)) : Congr v w := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by simpa using h2⟩
  · exact Or.inr ⟨by simpa using h1, h2⟩

lemma pairwise_noncongr {l : List (ℤ × ℤ)} (hpw : l.Pairwise (fun v w => ¬ Congr v w))
    {v w : ℤ × ℤ} (hv : v ∈ l) (hw : w ∈ l) (hne : v ≠ w) : ¬ Congr v w := by
  have : Std.Symm (fun v w : ℤ × ℤ => ¬ Congr v w) := ⟨fun a b h hc => h (congr_symm hc)⟩
  exact hpw.forall hv hw hne

lemma congr_refl (v : ℤ × ℤ) : Congr v v := Or.inl ⟨rfl, rfl⟩

lemma four_le_card {k : ℕ} {l : List (ℤ × ℤ)} (hw : IsWalk k l) : 4 ≤ k.primeFactors.card := by
  by_contra hcard
  push Not at hcard
  have hlen := walk_ge_six hw
  obtain ⟨hne, hseg, hpw, -, -⟩ := hw
  obtain ⟨z0, hz0⟩ := List.exists_mem_of_ne_nil l hne
  have hseg0 := hseg z0 hz0
  have hk1 := seg_k_pos hseg0
  have hPne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hk1
  obtain ⟨p₁, hp₁⟩ := hPne
  let τ : ℤ × ℤ → ℕ → Bool := fun w p => decide ((p : ℤ) ∣ z0.1 * w.2 - z0.2 * w.1)
  let ν : ℤ × ℤ → (↥(k.primeFactors.erase p₁) → Bool) :=
    fun w q => if τ w p₁ then τ w q else !τ w q
  have hnodup : l.Nodup := hpw.imp (fun {v w : ℤ × ℤ} (h : ¬ Congr v w) (hvw : v = w) => h (by subst hvw; exact congr_refl v))
  have hcardT : (Finset.univ : Finset (↥(k.primeFactors.erase p₁) → Bool)).card <
      l.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, Finset.card_erase_of_mem hp₁]
    have : 2 ^ (k.primeFactors.card - 1) ≤ 4 := by
      calc 2 ^ (k.primeFactors.card - 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 := by norm_num
    omega
  obtain ⟨w, hw1, w', hw2, hne', heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcardT
    (f := ν) (fun _ _ => Finset.mem_univ _)
  rw [List.mem_toFinset] at hw1 hw2
  have hsw := hseg w hw1
  have hsw' := hseg w' hw2
  have hmemP : ∀ p, p ∈ k.primeFactors → p.Prime ∧ p ∣ k := fun p hp =>
    ⟨(Nat.mem_primeFactors.1 hp).1, (Nat.mem_primeFactors.1 hp).2.1⟩
  have hb0 : ∀ p, p ∈ k.primeFactors → ¬ (p : ℤ) ∣ z0.2 := fun p hp =>
    (seg_prime_not_dvd hseg0 (hmemP p hp).1 (hmemP p hp).2).2
  -- relation between τ w and τ w' at every prime factor
  have hrel : ∀ p ∈ k.primeFactors, (τ w p = τ w' p ↔ τ w p₁ = τ w' p₁) := by
    intro p hp
    by_cases hpp : p = p₁
    · subst hpp; simp
    · have hq : p ∈ k.primeFactors.erase p₁ := Finset.mem_erase.2 ⟨hpp, hp⟩
      have := congrFun heq ⟨p, hq⟩
      simp only [ν] at this
      cases h1 : τ w p₁ <;> cases h2 : τ w' p₁ <;> simp [h1, h2] at this ⊢ <;>
        cases h3 : τ w p <;> cases h4 : τ w' p <;> simp_all
  have hcon : Congr w w' := by
    by_cases hsame : τ w p₁ = τ w' p₁
    · apply key_congr hsw hsw'
      intro p hp hpk
      have hpP : p ∈ k.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpk, by omega⟩
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have heqp := (hrel p hpP).2 hsame
      have hd1 := orient_dichotomy hseg0 hsw hp hpk
      have hd2 := orient_dichotomy hseg0 hsw' hp hpk
      have key : (p : ℤ) ∣ w.1 * w'.2 - w'.1 * w.2 := by
        by_cases ht : (p : ℤ) ∣ z0.1 * w.2 - z0.2 * w.1
        · have ht' : (p : ℤ) ∣ z0.1 * w'.2 - z0.2 * w'.1 := by
            have : τ w p = true := by simp [τ, ht]
            rw [this] at heqp
            simpa [τ] using heqp.symm
          exact trans_same hpZ (hb0 p hpP) ht ht'
        · have ht' : ¬ (p : ℤ) ∣ z0.1 * w'.2 - z0.2 * w'.1 := by
            have : τ w p = false := by simp [τ, ht]
            rw [this] at heqp
            simpa [τ] using heqp.symm
          exact trans_opp hpZ (hb0 p hpP) (hd1.resolve_left ht) (hd2.resolve_left ht')
      have : w.2 * w'.1 - w.1 * w'.2 = -(w.1 * w'.2 - w'.1 * w.2) := by ring
      rw [this]; exact dvd_neg.2 key
    · apply congr_conj
      apply key_congr hsw (seg_conj hsw')
      intro p hp hpk
      have hpP : p ∈ k.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpk, by omega⟩
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hneqp : τ w p ≠ τ w' p := fun h => hsame ((hrel p hpP).1 h)
      have hd1 := orient_dichotomy hseg0 hsw hp hpk
      have hd2 := orient_dichotomy hseg0 hsw' hp hpk
      have key : (p : ℤ) ∣ w.1 * w'.2 + w'.1 * w.2 := by
        by_cases ht : (p : ℤ) ∣ z0.1 * w.2 - z0.2 * w.1
        · have ht' : ¬ (p : ℤ) ∣ z0.1 * w'.2 - z0.2 * w'.1 := by
            intro h'
            apply hneqp
            simp [τ, ht, h']
          exact trans_mixed hpZ (hb0 p hpP) ht (hd2.resolve_left ht')
        · have ht' : (p : ℤ) ∣ z0.1 * w'.2 - z0.2 * w'.1 := by
            by_contra h'
            apply hneqp
            simp [τ, ht, h']
          exact trans_mixed' hpZ (hb0 p hpP) (hd1.resolve_left ht) ht'
      have : w.2 * w'.1 - w.1 * (-w'.2) = w.1 * w'.2 + w'.1 * w.2 := by ring
      simp only
      rw [this]; exact key
  exact pairwise_noncongr hpw hw1 hw2 hne' hcon

end OMA.A386671

open OMA.A386671 OMA.S_oeis_a386671 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386671.main := by
  refine ⟨fun k ⟨l, hw⟩ => ⟨fun p hp hpk => ?_, four_le_card hw⟩,
    fun k l hw => ⟨walk_even hw, walk_ge_six hw⟩⟩
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil l hw.1
  exact prime_mod_four (hw.2.1 v hv) hp hpk
