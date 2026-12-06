import OMAStatements.S_mo_453777

open OMA.S_mo_453777

private lemma map_eq_zero_of_dvd_pow {ψ : (ℕ → ℤ) →+ ℤ}
    (hsingle : ∀ i : ℕ, ψ (Pi.single i 1) = 0)
    (p : ℕ) (hp : 2 ≤ p) (b : ℕ → ℤ) (hb : ∀ i : ℕ, (p : ℤ) ^ i ∣ b i) :
    ψ b = 0 := by
  have hdvd : ∀ N : ℕ, (p : ℤ) ^ N ∣ ψ b := by
    intro N
    let blo : ℕ → ℤ := fun i => if i < N then b i else 0
    let c : ℕ → ℤ := fun i => if i < N then 0 else b i / (p : ℤ) ^ N
    have hsplit : b = blo + ((p : ℤ) ^ N) • c := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, blo, c]
      by_cases hi : i < N
      · simp [hi]
      · simp only [hi, ↓reduceIte, zero_add]
        have hNi : N ≤ i := Nat.not_lt.mp hi
        have hd : (p : ℤ) ^ N ∣ b i := dvd_trans (pow_dvd_pow (p : ℤ) hNi) (hb i)
        exact (Int.mul_ediv_cancel' hd).symm
    have hblo : blo = ∑ i ∈ Finset.range N, (b i) • Pi.single i (1 : ℤ) := by
      ext j
      simp only [blo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    have hψlo : ψ blo = 0 := by
      rw [hblo, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_zsmul, hsingle i, smul_zero]
    rw [hsplit, map_add, hψlo, zero_add, map_zsmul, smul_eq_mul]
    exact dvd_mul_right _ _
  by_contra hne
  have hpos : 0 < (ψ b).natAbs := Int.natAbs_pos.mpr hne
  have hle : p ^ (ψ b).natAbs ≤ (ψ b).natAbs := by
    have hd : ((p ^ (ψ b).natAbs : ℕ) : ℤ) ∣ ψ b := by
      simpa using hdvd (ψ b).natAbs
    have hdN : p ^ (ψ b).natAbs ∣ (ψ b).natAbs := Int.natCast_dvd.mp hd
    exact Nat.le_of_dvd hpos hdN
  have hgt : (ψ b).natAbs < p ^ (ψ b).natAbs :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp _)
  omega

private lemma specker_int (ψ : (ℕ → ℤ) →+ ℤ) (hsingle : ∀ i : ℕ, ψ (Pi.single i 1) = 0)
    (a : ℕ → ℤ) : ψ a = 0 := by
  let b₂ : ℕ → ℤ := fun i => (2 : ℤ) ^ i * (Nat.gcdA (2 ^ i) (3 ^ i) * a i)
  let b₃ : ℕ → ℤ := fun i => (3 : ℤ) ^ i * (Nat.gcdB (2 ^ i) (3 ^ i) * a i)
  have hdecomp : a = b₂ + b₃ := by
    ext i
    simp only [Pi.add_apply, b₂, b₃]
    have hcop : Nat.Coprime (2 ^ i) (3 ^ i) := (by decide : Nat.Coprime 2 3).pow i i
    have hbez : (1 : ℤ) = (2 ^ i : ℕ) * Nat.gcdA (2 ^ i) (3 ^ i) +
        (3 ^ i : ℕ) * Nat.gcdB (2 ^ i) (3 ^ i) := by
      have := Nat.gcd_eq_gcd_ab (2 ^ i) (3 ^ i)
      rw [hcop.gcd_eq_one] at this
      exact_mod_cast this
    push_cast at hbez
    calc a i = 1 * a i := (one_mul _).symm
      _ = ((2 : ℤ) ^ i * Nat.gcdA (2 ^ i) (3 ^ i) + (3 : ℤ) ^ i * Nat.gcdB (2 ^ i) (3 ^ i)) * a i := by
          rw [← hbez]
      _ = (2 : ℤ) ^ i * (Nat.gcdA (2 ^ i) (3 ^ i) * a i) +
          (3 : ℤ) ^ i * (Nat.gcdB (2 ^ i) (3 ^ i) * a i) := by ring
  rw [hdecomp, map_add,
    map_eq_zero_of_dvd_pow hsingle 2 (by norm_num) b₂ (fun i => dvd_mul_right _ _),
    map_eq_zero_of_dvd_pow hsingle 3 (by norm_num) b₃ (fun i => dvd_mul_right _ _),
    add_zero]

private def ZSeq : Type := ℕ → ℤ

private instance : CommRing ZSeq := inferInstanceAs (CommRing (ℕ → ℤ))

private def ZSeq.ofFun (f : ℕ → ℤ) : ZSeq := f
private def ZSeq.eval (x : ZSeq) (k : ℕ) : ℤ := x k

theorem OMA.solution : type_of% @OMA.S_mo_453777.main := by
  refine ⟨ZSeq, inferInstance, ?_, ?_⟩
  · intro μ hμ
    apply LinearMap.ext
    intro v
    funext k
    change (μ v).eval k = 0
    let ek : ZSeq := ZSeq.ofFun (Pi.single k 1)
    let ψ : (ℕ → ℤ) →+ ℤ :=
      { toFun := fun a => (μ (fun i => ZSeq.ofFun (fun _ => a i))).eval k
        map_zero' := by
          have : (fun i => ZSeq.ofFun (fun _ => (0 : ℕ → ℤ) i)) = 0 := rfl
          rw [this, map_zero]; rfl
        map_add' := fun a b => by
          have : (fun i => ZSeq.ofFun (fun _ => (a + b) i)) =
              (fun i => ZSeq.ofFun (fun _ => a i)) + (fun i => ZSeq.ofFun (fun _ => b i)) := rfl
          rw [this, map_add]; rfl }
    have hψ_single : ∀ i : ℕ, ψ (Pi.single i 1) = 0 := by
      intro i
      change (μ (fun j => ZSeq.ofFun (fun _ => (Pi.single i (1 : ℤ) : ℕ → ℤ) j))).eval k = 0
      have hconst : (fun j => ZSeq.ofFun (fun _ => (Pi.single i (1 : ℤ) : ℕ → ℤ) j)) =
          Pi.single i (1 : ZSeq) := by
        funext j m
        by_cases hj : j = i
        · subst hj; simp only [ZSeq.ofFun, Pi.single_eq_same]; rfl
        · simp only [ZSeq.ofFun, Pi.single_eq_of_ne hj]; rfl
      rw [hconst, hμ i]
      rfl
    have hsmul : ek • v = ek • (fun i => ZSeq.ofFun (fun _ => (v i).eval k)) := by
      funext i m
      change (ek.eval m) * ((v i).eval m) = (ek.eval m) * ((v i).eval k)
      by_cases hm : m = k
      · subst hm; rfl
      · have h0 : ek.eval m = 0 := Pi.single_eq_of_ne (M := fun _ : ℕ => ℤ) hm 1
        rw [h0, zero_mul, zero_mul]
    have hμk : (μ v).eval k = ψ (fun i => (v i).eval k) := by
      have h1 : (ek * μ v).eval k = (ek * μ (fun i => ZSeq.ofFun (fun _ => (v i).eval k))).eval k := by
        have h2 : μ (ek • v) = μ (ek • (fun i => ZSeq.ofFun (fun _ => (v i).eval k))) :=
          congrArg μ hsmul
        rw [map_smul, map_smul] at h2
        exact congrArg (fun f : ZSeq => f.eval k) h2
      have hek1 : ek.eval k = 1 := Pi.single_eq_same (M := fun _ : ℕ => ℤ) k 1
      change ek.eval k * (μ v).eval k = ek.eval k * ψ (fun i => (v i).eval k) at h1
      simpa [hek1] using h1
    rw [hμk]
    exact specker_int ψ hψ_single (fun i => (v i).eval k)
  · intro hspec
    let diag : (ℕ → ZSeq) →ₗ[ZSeq] ZSeq :=
      { toFun := fun v => ZSeq.ofFun (fun n => (v n).eval n)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨x, hx⟩ := hspec diag
    let m : ℕ := x.support.sup id + 1
    have hm_not : m ∉ x.support := by
      intro hmem
      have hle : m ≤ x.support.sup id := Finset.le_sup (f := id) hmem
      omega
    have hdiag_m : (diag (Pi.single m (1 : ZSeq))).eval m = 1 := by
      change ((Pi.single m (1 : ZSeq) : ℕ → ZSeq) m).eval m = 1
      rw [Pi.single_eq_same]
      rfl
    have hsum_m : (x.sum (fun i a => (Pi.single m (1 : ZSeq) : ℕ → ZSeq) i * a)).eval m = 0 := by
      rw [Finsupp.sum]
      have hzero : ∑ i ∈ x.support, (Pi.single m (1 : ZSeq) : ℕ → ZSeq) i * x i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have him : i ≠ m := fun h => hm_not (h ▸ hi)
        simp [Pi.single_eq_of_ne him]
      rw [hzero]
      rfl
    have heq := congrArg (fun f : ZSeq => f.eval m) (hx (Pi.single m 1))
    rw [hdiag_m, hsum_m] at heq
    exact one_ne_zero heq
