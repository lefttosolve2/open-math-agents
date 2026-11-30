import OMAStatements.S_arxiv_2509_02319

open scoped BigOperators
open OMA.S_arxiv_2509_02319

private theorem coprime_iff_lifts {I : Type} [Fintype I] (n : I → ℕ) (hn : ∀ i, 0 < n i) :
    ((∀ y : I → ℚ, (∃ i, y i ≠ 0) →
      ∃ (c : ℚ) (x : I → ℚ), c ≠ 0 ∧ ∀ i, x i ^ n i = c * y i) ↔
      Pairwise (fun i j => Nat.Coprime (n i) (n j))) := by
  classical
  constructor
  · intro hlift i j hij
    let y (a : I) : ℚ := if a = i then 2 else 1
    obtain ⟨c, x, hc, hx⟩ := hlift y ⟨i, by norm_num [y]⟩
    have hi := congrArg (padicValRat 2) (hx i)
    have hj := congrArg (padicValRat 2) (hx j)
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have htwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
    rw [padicValRat.pow, show y i = 2 by simp [y],
      padicValRat.mul hc (by norm_num), htwo] at hi
    rw [padicValRat.pow, show y j = 1 by simp [y, hij.symm], mul_one] at hj
    change (n i).gcd (n j) = 1
    have hdi : ((n i).gcd (n j) : ℤ) ∣ (n i : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_left (n i) (n j)
    have hdj : ((n i).gcd (n j) : ℤ) ∣ (n j : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right (n i) (n j)
    have hd := dvd_sub (dvd_mul_of_dvd_left hdi (padicValRat 2 (x i)))
      (dvd_mul_of_dvd_left hdj (padicValRat 2 (x j)))
    have he : (n i : ℤ) * padicValRat 2 (x i) - (n j : ℤ) * padicValRat 2 (x j) = 1 := by
      omega
    rw [he] at hd
    exact Nat.dvd_one.mp (by exact_mod_cast hd)
  · intro hpair y _
    let r (j i : I) : ℕ := if i = j then n i - 1 else 0
    let e (j : I) := Nat.chineseRemainderOfFinset (r j) n Finset.univ
      (fun i _ => (hn i).ne') (fun _ _ _ _ hij => hpair hij)
    let z (i : I) : ℚ := if y i = 0 then 1 else y i
    have hz (i : I) : z i ≠ 0 := by
      unfold z
      split <;> simp_all
    let c : ℚ := ∏ j, z j ^ (e j).val
    let a (i j : I) : ℕ := if i = j then 1 else 0
    have hd (i j : I) : n i ∣ (e j).val + a i j := by
      have h := (e j).property i (Finset.mem_univ i)
      by_cases hij : i = j
      · have h' := (show (e j).val ≡ n i - 1 [MOD n i] by simpa [r, hij] using h).add_right 1
        rw [Nat.sub_add_cancel (hn i)] at h'
        simpa [a, hij] using Nat.modEq_zero_iff_dvd.mp (h'.trans Nat.modulus_modEq_zero)
      · simpa [a, hij] using Nat.modEq_zero_iff_dvd.mp (by simpa [r, hij] using h)
    let x (i : I) : ℚ := if y i = 0 then 0 else ∏ j, z j ^ (((e j).val + a i j) / n i)
    refine ⟨c, x, Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hz i)), ?_⟩
    intro i
    by_cases hi : y i = 0
    · simp [x, hi, zero_pow (hn i).ne']
    · have hsingle : ∏ j, z j ^ a i j = z i := by
        rw [Finset.prod_eq_single i]
        · simp [a]
        · intro j _ hj
          simp [a, Ne.symm hj]
        · simp
      calc
        x i ^ n i = ∏ j, z j ^ ((e j).val + a i j) := by
          simp only [x, if_neg hi, ← Finset.prod_pow, ← pow_mul]
          exact Finset.prod_congr rfl fun j _ => by rw [Nat.div_mul_cancel (hd i j)]
        _ = c * y i := by
          simp only [pow_add, Finset.prod_mul_distrib, hsingle, c, z, if_neg hi]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02319.main := by
  intro d weight hw
  refine coprime_iff_lifts _ (fun i => ?_)
  have hp : 0 < Finset.univ.lcm weight :=
    Nat.pos_of_ne_zero (by simp [Finset.lcm_eq_zero_iff, fun j => (hw j).ne'])
  exact Nat.div_pos (Nat.le_of_dvd hp (Finset.dvd_lcm (Finset.mem_univ i))) (hw i)
