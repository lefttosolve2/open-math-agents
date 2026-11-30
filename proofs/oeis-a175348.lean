import OMAStatements.S_oeis_a175348

namespace A175348
open OMA.S_oeis_a175348
open scoped BigOperators

private def exponent (d : ℕ) : ℕ :=
  if d = 1 then 0 else if d = 7 then 1 else if d = 9 then 2 else 3

private theorem digit (d p : ℕ) (hd : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9)
    (h : p ≡ 3 ^ exponent d [MOD 20]) : p ^ p % 10 = d := by
  have h₁ := h.of_dvd (show 10 ∣ 20 by decide)
  have h₂ := h.of_dvd (show 4 ∣ 20 by decide)
  have calcDigit (b : ℕ) (hb : b ^ 4 ≡ 1 [MOD 10]) :
      b ^ p ≡ b ^ (p % 4) [MOD 10] := by
    conv_lhs => rw [← Nat.mod_add_div p 4, pow_add, pow_mul]
    simpa using (hb.pow (p / 4)).mul_left (b ^ (p % 4))
  have h₃ := h₁.pow p
  rcases hd with rfl | rfl | rfl | rfl <;>
    norm_num [exponent, Nat.ModEq] at h₂ h₃ ⊢
  · exact h₃
  all_goals
    rw [h₃]
    first
    | have hh := calcDigit 27 (by decide)
      rw [h₂] at hh
      exact hh
    | have hh := calcDigit 3 (by decide)
      rw [h₂] at hh
      exact hh
    | have hh := calcDigit 9 (by decide)
      rw [h₂] at hh
      exact hh

-- Choose a modulus containing the small primes and a unit congruent to 3 modulo 20.
private theorem base (k : ℕ) :
    ∃ M g : ℕ, 0 < M ∧ 20 ∣ M ∧
      (∀ p ≤ k, Nat.Prime p → p ∣ M) ∧ g.Coprime M ∧ g ≡ 3 [MOD 20] := by
  let S := (Finset.range (k+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5
  let F := ∏ p ∈ S, p
  have hF : (20 : ℕ).Coprime F := Nat.Coprime.prod_right fun p hp => by
    have hp' := (Finset.mem_filter.mp hp).2
    apply ((hp'.1.coprime_iff_not_dvd).mpr ?_).symm
    intro h
    have he : p ∣ 2 * 2 * 5 := h
    rcases hp'.1.dvd_mul.mp he with he | he
    · rcases hp'.1.dvd_mul.mp he with he | he <;>
        exact hp'.2.1 ((Nat.prime_dvd_prime_iff_eq hp'.1 Nat.prime_two).mp he)
    · exact hp'.2.2 ((Nat.prime_dvd_prime_iff_eq hp'.1 Nat.prime_five).mp he)
  let g := Nat.chineseRemainder hF 3 1
  refine ⟨20 * F, g, Nat.mul_pos (by decide) (Finset.prod_pos fun p hp =>
    (Finset.mem_filter.mp hp).2.1.pos), (dvd_mul_right 20 F), ?_, ?_, g.prop.1⟩
  · intro p hpk hp
    by_cases h₂ : p = 2
    · subst p
      exact dvd_mul_of_dvd_left (by decide) _
    by_cases h₅ : p = 5
    · subst p
      exact dvd_mul_of_dvd_left (by decide) _
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, h₂, h₅⟩)) _
  · exact Nat.coprime_mul_iff_right.mpr
      ⟨g.prop.1.gcd_eq.trans (by decide), g.prop.2.gcd_eq.trans (Nat.gcd_one_left _)⟩

-- For each unwanted offset, add a fresh prime divisor while preserving earlier congruences.
private theorem cover {k M₀ T : ℕ} (f : Fin k → ℕ) (hf : ∀ i, f i ≤ T)
    (hM₀ : 0 < M₀) (hc : ∀ i, (f i).Coprime M₀) (l : ℕ) (hl : l ≤ T+1) :
    ∃ M B : ℕ, 0 < M ∧ M₀ ∣ M ∧ M₀ ∣ B ∧
      (∀ p, p.Prime → p ∣ M → ∀ i, ¬ p ∣ B + f i) ∧
      (∀ t < l, (∀ i, t ≠ f i) → ∃ q, q.Prime ∧ q ∣ M ∧ q ∣ B + t) := by
  classical
  induction l with
  | zero =>
    refine ⟨M₀, 0, hM₀, dvd_rfl, dvd_zero _, ?_, by simp⟩
    intro p hp hpm i
    simpa using ((hp.coprime_iff_not_dvd).mp
      ((hc i).symm.coprime_dvd_left hpm))
  | succ l ih =>
    obtain ⟨M, B, hM, hMdiv, hBdiv, hclean, hgap⟩ := ih (by omega)
    by_cases h : ∀ i, l ≠ f i
    · obtain ⟨q, hqgt, hq⟩ := Nat.exists_infinite_primes (M+T+2)
      have hqM : q.Coprime M := hq.coprime_iff_not_dvd.mpr fun hd =>
        (show ¬ q ≤ M by omega) (Nat.le_of_dvd hM hd)
      let C := Nat.chineseRemainder hqM.symm B (q-l)
      have hmod (p t : ℕ) (hp : p ∣ M) : p ∣ (C : ℕ) + t ↔ p ∣ B + t := by
        have hh := ((C.prop.1.of_dvd hp).add_right t)
        change ((↑C + t) % p) = (B+t) % p at hh
        simp only [Nat.dvd_iff_mod_eq_zero, hh]
      have hqdiv : q ∣ (C : ℕ) + l := by
        have hh := C.prop.2.add_right l
        rw [Nat.sub_add_cancel (by omega : l ≤ q)] at hh
        simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero] using hh
      refine ⟨M*q, C, Nat.mul_pos hM hq.pos, dvd_mul_of_dvd_left hMdiv _,
        ?_, ?_, ?_⟩
      · simpa using (hmod M₀ 0 hMdiv).mpr (by simpa using hBdiv)
      · intro p hp hpm i
        rcases hp.dvd_mul.mp hpm with hpM | hpq
        · exact fun hd => hclean p hp hpM i ((hmod p (f i) hpM).mp hd)
        · have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
          subst p
          intro hd
          have hh := C.prop.2.add_right (f i)
          have hd' : q ∣ q-l + f i := by
            rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
            exact (show (↑C + f i) % q = (q-l+f i) % q from hh).symm.trans hd
          have hlow : 0 < q-l + f i := by omega
          have hhigh : q-l + f i < q+q := by have := hf i; omega
          obtain ⟨u, hu⟩ := hd'
          have hu₁ : u ≠ 0 := by rintro rfl; simp at hu; omega
          have hu₂ : u < 2 := by
            by_contra! hh
            have := Nat.mul_le_mul_left q hh
            omega
          have : u = 1 := by omega
          rw [this, mul_one] at hu
          exact h i (by omega)
      · intro t ht ht'
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with htl | rfl
        · obtain ⟨p, hp, hpm, hpb⟩ := hgap t htl ht'
          exact ⟨p, hp, dvd_mul_of_dvd_left hpm _, (hmod p t hpm).mpr hpb⟩
        · exact ⟨q, hq, dvd_mul_left .., hqdiv⟩
    · exact ⟨M, B, hM, hMdiv, hBdiv, hclean,
        fun t ht ht' => hgap t (by
          by_contra! hn
          have he : t = l := by omega
          subst t
          exact h ht') ht'⟩

private theorem admissible {k M B : ℕ} (f : Fin k → ℕ)
    (hsmall : ∀ p ≤ k, p.Prime → p ∣ M)
    (hclean : ∀ p, p.Prime → p ∣ M → ∀ i, ¬p ∣ B + f i) :
    ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣
      ∏ i : Fin k, ((M : ℤ) * n + (↑(B + f i) : ℤ)) := by
  classical
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have aux (n : ℤ) (hn : ∀ i : Fin k,
      (M : ZMod p) * (n : ZMod p) + (↑(B + f i) : ZMod p) ≠ 0) :
      ¬ (p : ℤ) ∣ ∏ i : Fin k, ((M : ℤ) * n + (↑(B + f i) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa only [Nat.cast_add] using hn i
  by_cases hpm : p ∣ M
  · refine ⟨0, aux 0 fun i => ?_⟩
    simpa using (fun hh => hclean p hp hpm i
      (ZMod.natCast_eq_zero_iff (B + f i) p |>.mp hh))
  · have hMp : (M : ZMod p) ≠ 0 := fun h => hpm ((ZMod.natCast_eq_zero_iff M p).mp h)
    -- Each form excludes one residue, and there are more residues than forms.
    let bad : Fin k → ZMod p := fun i => -(↑(B + f i) : ZMod p) / (M : ZMod p)
    have hcard : (Finset.univ.image bad).card < (Finset.univ : Finset (ZMod p)).card := by
      have hle := Finset.card_image_le (s := Finset.univ) (f := bad)
      simp only [Finset.card_univ, Fintype.card_fin, ZMod.card] at hle ⊢
      exact hle.trans_lt (lt_of_not_ge fun h => hpm (hsmall p h hp))
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨x.val, aux _ fun i h => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)⟩
    have hx' : ((x.val : ℤ) : ZMod p) = x := by simp
    rw [hx'] at h
    apply (div_eq_iff hMp).mpr
    linear_combination -h

private theorem infinitePrimes : (Set.ofPred Nat.Prime).Infinite :=
  Set.infinite_of_forall_exists_gt fun n => by
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n+1)
    exact ⟨p, hp, h⟩

private theorem enumerate {k : ℕ} {P : ℕ → ℕ}
    (hm : StrictMono P) (hp : ∀ j < k, (P j).Prime)
    (hg : ∀ j, j+1 < k → ∀ t, P j < t → t < P (j+1) → ¬ t.Prime)
    (hk : 0 < k) :
    ∃ i, ∀ j < k, Nat.nth Nat.Prime (i+j) = P j := by
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) (hp 0 hk)
  have hn := Nat.nth_strictMono infinitePrimes
  refine ⟨i, fun j => ?_⟩
  induction j with
  | zero => intro _; simpa only [Nat.add_zero] using hi
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    obtain ⟨m, hm'⟩ := Nat.subset_range_nth (p := Nat.Prime) (hp (j+1) hj)
    have hgt : i+j < m := hn.lt_iff_lt.mp (hprev ▸ hm' ▸ hm (Nat.lt_succ_self j))
    have he : m = i+j+1 := by
      by_contra! hne
      have hl : i+j+1 < m := by omega
      exact hg j hj _ (hprev ▸ hn (Nat.lt_succ_self (i+j))) (hm' ▸ hn hl)
        (Nat.nth_mem_of_infinite infinitePrimes _)
    simpa only [he, Nat.add_assoc] using hm'

private theorem blocks (D : Dickson) (w : List ℕ)
    (hw : ∀ x ∈ w, x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9) :
    ∃ i : ℕ, ∀ j : ℕ, (hj : j < w.length) → a (i+1+j) = w.get ⟨j, hj⟩ := by
  let k := w.length
  by_cases hk : 0 < k
  swap
  · exact ⟨0, fun j hj => False.elim (hk (Nat.zero_lt_of_lt hj))⟩
  obtain ⟨M₀, g, hM₀, h20, hsmall, hg, hg20⟩ := base k
  let r (j : ℕ) := g ^ exponent (w[j]?.getD 1) % M₀
  let f (j : ℕ) := M₀*j + r j
  have hr (j : ℕ) : r j < M₀ := Nat.mod_lt _ hM₀
  have hfm : StrictMono f := by
    intro i j hij
    have h := Nat.mul_le_mul_left M₀ (show i+1 ≤ j from hij)
    rw [mul_add, mul_one] at h
    specialize hr i
    dsimp [f]
    omega
  have hf (i : Fin k) : f i ≤ M₀*k := by
    have h := Nat.mul_le_mul_left M₀ (show i.val+1 ≤ k from i.isLt)
    rw [mul_add, mul_one] at h
    specialize hr i
    dsimp [f]
    omega
  have hmod (j : ℕ) : f j ≡ g ^ exponent (w[j]?.getD 1) [MOD M₀] := by
    simp [f, r, Nat.ModEq, Nat.add_mod, Nat.mul_mod_right]
  have hcop (i : Fin k) : (f i).Coprime M₀ :=
    (hmod i).gcd_eq.trans (hg.pow_left _)
  obtain ⟨M, B, hM, hMM, hMB, hclean, hgap⟩ :=
    cover (fun i : Fin k => f i) hf hM₀ hcop (M₀*k+1) le_rfl
  have hbig := D k (fun _ => M) (fun i => (↑(B + f i) : ℤ))
    (fun _ => by exact_mod_cast hM)
    (admissible (fun i : Fin k => f i) (fun p h hp => (hsmall p h hp).trans hMM) hclean)
  obtain ⟨n, hn, hnM⟩ := hbig.exists_gt M
  let P (j : ℕ) := M*n+B+f j
  have hp (j : ℕ) (hj : j < k) : (P j).Prime := by
    have hh := (hn ⟨j, hj⟩).2
    have he : ((M : ℤ) * (n : ℤ) + ↑(B + f j)) = (P j : ℤ) := by
      push_cast [P]
      ring
    rwa [he, Int.natAbs_natCast] at hh
  have hm : StrictMono P := fun _ _ h => Nat.add_lt_add_left (hfm h) _
  obtain ⟨i, hi⟩ := enumerate hm hp (fun j hj t ht ht' htp => by
    let u := t-(M*n+B)
    have he : t = M*n+B+u := by dsimp [u, P] at *; omega
    have hu : u < M₀*k+1 := by
      have hbound : f (j+1) ≤ M₀*k := hf ⟨j+1, hj⟩
      dsimp [P] at ht'
      omega
    have hne (v : Fin k) : u ≠ f v := by
      intro hh
      have htv : t = P v := by simp [he, hh, P]
      have h₁ := hm.lt_iff_lt.mp (htv ▸ ht)
      have h₂ := hm.lt_iff_lt.mp (htv ▸ ht')
      omega
    obtain ⟨q, hq, hqM, hqB⟩ := hgap u hu hne
    have hqt : q ∣ t := by
      rw [he, add_assoc]
      exact dvd_add (dvd_mul_of_dvd_left hqM _) hqB
    have hqle := Nat.le_of_dvd hM hqM
    have hnle : n ≤ M*n := by simpa using Nat.mul_le_mul_right n hM
    exact (show q ≠ t by omega) ((Nat.prime_dvd_prime_iff_eq hq htp).mp hqt)) hk
  refine ⟨i, fun j hj => ?_⟩
  have hprime : prime (i+1+j) = P j := by
    unfold prime
    rw [show i+1+j-1 = i+j by omega, hi j hj]
  rw [a, hprime]
  have hb : 20 ∣ M*n+B := dvd_add (dvd_mul_of_dvd_left (h20.trans hMM) _) (h20.trans hMB)
  have hP : P j ≡ f j [MOD 20] := by
    simpa [P] using (Nat.modEq_zero_iff_dvd.mpr hb).add_right (f j)
  have hget : w[j]?.getD 1 = w.get ⟨j, hj⟩ := by simp [List.getElem?_eq_getElem hj]
  apply digit _ _ (hw _ (List.get_mem _ _))
  simpa only [hget] using (hP.trans ((hmod j).of_dvd h20)).trans (hg20.pow _)

private noncomputable def tail (i : ℕ) : ℝ :=
  ∑' j : ℕ, ((a (i+1+j) : ℝ) / 10) * (1/10 : ℝ)^j

private theorem geom : Summable (fun j : ℕ => (1/10 : ℝ)^j) :=
  summable_geometric_of_norm_lt_one (by norm_num)

private theorem tailTermBound (i j : ℕ) :
    (a (i+1+j) : ℝ) / 10 * (1/10 : ℝ)^j ≤ (9/10 : ℝ) * (1/10 : ℝ)^j := by
  have h : a (i+1+j) ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  gcongr
  exact_mod_cast h

private theorem tailSummable (i : ℕ) :
    Summable (fun j : ℕ => (a (i+1+j) : ℝ) / 10 * (1/10 : ℝ)^j) :=
  (geom.mul_left (9/10 : ℝ)).of_nonneg_of_le (fun _ => by positivity) (tailTermBound i)

private theorem tailBounds (i : ℕ) :
    0 ≤ tail i ∧ tail i ≤ 1 := by
  refine ⟨tsum_nonneg (fun _ => by positivity), ?_⟩
  calc
    tail i ≤ ∑' j : ℕ, (9/10 : ℝ) * (1/10 : ℝ)^j :=
      Summable.tsum_le_tsum (tailTermBound i) (tailSummable i) (geom.mul_left _)
    _ = 1 := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]
      norm_num

private theorem tailStep (i : ℕ) : 10 * tail i = (a (i+1) : ℝ) + tail (i+1) := by
  unfold tail
  rw [(tailSummable i).tsum_eq_zero_add]
  simp only [Nat.add_zero, pow_zero, mul_one]
  have hh (j : ℕ) :
      (a (i+1+(j+1)) : ℝ) / 10 * (1/10 : ℝ)^(j+1) =
        (1/10 : ℝ) * ((a (i+1+1+j) : ℝ) / 10 * (1/10 : ℝ)^j) := by
    rw [show i+1+(j+1) = i+1+1+j by omega, pow_succ]
    ring
  simp_rw [hh, tsum_mul_left]
  ring

private theorem tailZero : tail 0 = N := by
  unfold tail N
  congr 1
  funext j
  simp only [Nat.zero_add, Nat.add_comm 1 j, div_eq_mul_inv, pow_succ]
  simp only [one_mul, mul_inv_rev, ← inv_pow]
  ring

private theorem irrational (D : Dickson) : Irrational N := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  let d := q.den
  have hd : 0 < d := q.den_pos
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hint (i : ℕ) : ∃ z : ℤ, (d : ℝ) * tail i = z := by
    induction i with
    | zero =>
      refine ⟨q.num, ?_⟩
      rw [tailZero, hq, Rat.cast_def]
      field_simp
      dsimp [d]
      ring
    | succ i ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨10*z - (d : ℤ)*(a (i+1) : ℤ), ?_⟩
      push_cast
      linear_combination 10 * hz - (d : ℝ) * (tailStep i)
  -- A run of ones followed by a three puts the tail just above 1/9.
  let k := 9*d+1
  let w := List.replicate k 1 ++ [3]
  have hword (x : ℕ) (hx : x ∈ w) : x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9 := by
    rcases List.mem_append.mp hx with h₁ | h₃
    · exact Or.inl (List.eq_of_mem_replicate h₁)
    · exact Or.inr (Or.inl (List.mem_singleton.mp h₃))
  obtain ⟨i, hi⟩ := blocks D w hword
  have hwlen : w.length = k+1 := by simp [w]
  have h₁ (j : ℕ) (hj : j < k) : a (i+j+1) = 1 := by
    have hh := hi j (by rw [hwlen]; omega)
    rw [show i+j+1 = i+1+j by omega, hh]
    change w[j] = 1
    simp [w, List.getElem_append_left, hj]
  have h₃ : a (i+k+1) = 3 := by
    have hh := hi k (by rw [hwlen]; omega)
    rw [show i+k+1 = i+1+k by omega, hh]
    change w[k] = 3
    simp [w, List.getElem_append_right]
  have hpow (j : ℕ) (hj : j ≤ k) :
      (10 : ℝ)^j * (tail i - 1/9) = tail (i+j) - 1/9 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := tailStep (i+j)
      rw [h₁ j (by omega)] at hs
      push_cast at hs
      rw [pow_succ, mul_right_comm, ih (by omega), ← Nat.add_assoc]
      linarith
  have hlarge : (9 : ℝ)*d < 10^k := by
    have hk' : k ≤ (10 : ℕ)^k := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 10))
    have hcast : (k : ℝ) ≤ 10^k := by exact_mod_cast hk'
    dsimp [k] at hcast
    push_cast at hcast
    linarith
  have hlast := tailStep (i+k)
  rw [h₃] at hlast
  push_cast at hlast
  have htpos : 0 < tail (i+k) - 1/9 := by linarith [(tailBounds (i+k+1)).1]
  have htlt : tail (i+k) - 1/9 < 1 := by linarith [(tailBounds (i+k)).2]
  obtain ⟨z, hz⟩ := hint i
  have hz' : ((9*z - d : ℤ) : ℝ) = (9 * d : ℝ) * (tail i - 1/9) := by
    push_cast
    linear_combination -9 * hz
  have hp := hpow k le_rfl
  have ht : 0 < tail i - 1/9 := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (10 : ℝ)^k) hle
    linarith
  have hlt : (9 * d : ℝ) * (tail i - 1/9) < 1 :=
    (mul_lt_mul_of_pos_right hlarge ht).trans (hp ▸ htlt)
  have hzpos : 0 < (9*z - d : ℤ) := by
    exact_mod_cast (show (0 : ℝ) < ((9*z - d : ℤ) : ℝ) by rw [hz']; positivity)
  have hzlt : (9*z - d : ℤ) < 1 := by
    exact_mod_cast (show ((9*z - d : ℤ) : ℝ) < 1 by rwa [hz'])
  omega

end A175348

theorem OMA.solution : type_of% @OMA.S_oeis_a175348.main := by
  intro D
  exact ⟨A175348.blocks D, A175348.irrational D⟩
