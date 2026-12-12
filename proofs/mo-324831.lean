import OMAStatements.S_mo_324831
import Mathlib

/-!
Part 1 is the standard splitting of a central extension with a homomorphic section.
The Clifford identities are checked entry by entry (16 entries each).  For the Levi
characterization, the commutation relations with `E_1`, `E_2`, `F_1` force
`B = A.a • g`, `A.b = A.c = 0`, `A.d = A.a det g`.  `2 p^2 = q^2` has no solution with
`q ≠ 0` by descent.  For part 3 the `(1,2)` entry of the conjugate vanishes.  For the
torus, `prodSelected` and `prodAll` are rewritten as `Finset` products.
-/

open OMA.S_mo_324831 in
theorem OMA.solution : type_of% @OMA.S_mo_324831.main := by
  have hE1 : ∀ (K : Type) [CommRing K],
      (cliffE1 (K := K) 0 0 = 0 ∧ cliffE1 (K := K) 0 1 = 0 ∧ cliffE1 (K := K) 0 2 = 0 ∧
       cliffE1 (K := K) 0 3 = 0 ∧ cliffE1 (K := K) 1 0 = 1 ∧ cliffE1 (K := K) 1 1 = 0 ∧
       cliffE1 (K := K) 1 2 = 0 ∧ cliffE1 (K := K) 1 3 = 0 ∧ cliffE1 (K := K) 2 0 = 0 ∧
       cliffE1 (K := K) 2 1 = 0 ∧ cliffE1 (K := K) 2 2 = 0 ∧ cliffE1 (K := K) 2 3 = 0 ∧
       cliffE1 (K := K) 3 0 = 0 ∧ cliffE1 (K := K) 3 1 = 0 ∧ cliffE1 (K := K) 3 2 = 1 ∧
       cliffE1 (K := K) 3 3 = 0) :=
    fun K _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hE2 : ∀ (K : Type) [CommRing K],
      (cliffE2 (K := K) 0 0 = 0 ∧ cliffE2 (K := K) 0 1 = 0 ∧ cliffE2 (K := K) 0 2 = 0 ∧
       cliffE2 (K := K) 0 3 = 0 ∧ cliffE2 (K := K) 1 0 = 0 ∧ cliffE2 (K := K) 1 1 = 0 ∧
       cliffE2 (K := K) 1 2 = 0 ∧ cliffE2 (K := K) 1 3 = 0 ∧ cliffE2 (K := K) 2 0 = 1 ∧
       cliffE2 (K := K) 2 1 = 0 ∧ cliffE2 (K := K) 2 2 = 0 ∧ cliffE2 (K := K) 2 3 = 0 ∧
       cliffE2 (K := K) 3 0 = 0 ∧ cliffE2 (K := K) 3 1 = -1 ∧ cliffE2 (K := K) 3 2 = 0 ∧
       cliffE2 (K := K) 3 3 = 0) :=
    fun K _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hF1 : ∀ (K : Type) [CommRing K],
      (cliffF1 (K := K) 0 0 = 0 ∧ cliffF1 (K := K) 0 1 = 1 ∧ cliffF1 (K := K) 0 2 = 0 ∧
       cliffF1 (K := K) 0 3 = 0 ∧ cliffF1 (K := K) 1 0 = 0 ∧ cliffF1 (K := K) 1 1 = 0 ∧
       cliffF1 (K := K) 1 2 = 0 ∧ cliffF1 (K := K) 1 3 = 0 ∧ cliffF1 (K := K) 2 0 = 0 ∧
       cliffF1 (K := K) 2 1 = 0 ∧ cliffF1 (K := K) 2 2 = 0 ∧ cliffF1 (K := K) 2 3 = 1 ∧
       cliffF1 (K := K) 3 0 = 0 ∧ cliffF1 (K := K) 3 1 = 0 ∧ cliffF1 (K := K) 3 2 = 0 ∧
       cliffF1 (K := K) 3 3 = 0) :=
    fun K _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hF2 : ∀ (K : Type) [CommRing K],
      (cliffF2 (K := K) 0 0 = 0 ∧ cliffF2 (K := K) 0 1 = 0 ∧ cliffF2 (K := K) 0 2 = 1 ∧
       cliffF2 (K := K) 0 3 = 0 ∧ cliffF2 (K := K) 1 0 = 0 ∧ cliffF2 (K := K) 1 1 = 0 ∧
       cliffF2 (K := K) 1 2 = 0 ∧ cliffF2 (K := K) 1 3 = -1 ∧ cliffF2 (K := K) 2 0 = 0 ∧
       cliffF2 (K := K) 2 1 = 0 ∧ cliffF2 (K := K) 2 2 = 0 ∧ cliffF2 (K := K) 2 3 = 0 ∧
       cliffF2 (K := K) 3 0 = 0 ∧ cliffF2 (K := K) 3 1 = 0 ∧ cliffF2 (K := K) 3 2 = 0 ∧
       cliffF2 (K := K) 3 3 = 0) :=
    fun K _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEB : ∀ (K : Type) [CommRing K] (A B : Mat2 K),
      (evenBlock A B 0 0 = A.a ∧ evenBlock A B 0 1 = 0 ∧ evenBlock A B 0 2 = 0 ∧
       evenBlock A B 0 3 = A.b ∧ evenBlock A B 1 0 = 0 ∧ evenBlock A B 1 1 = B.a ∧
       evenBlock A B 1 2 = B.b ∧ evenBlock A B 1 3 = 0 ∧ evenBlock A B 2 0 = 0 ∧
       evenBlock A B 2 1 = B.c ∧ evenBlock A B 2 2 = B.d ∧ evenBlock A B 2 3 = 0 ∧
       evenBlock A B 3 0 = A.c ∧ evenBlock A B 3 1 = 0 ∧ evenBlock A B 3 2 = 0 ∧
       evenBlock A B 3 3 = A.d) :=
    fun K _ A B =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G Z M _ _ _ ι π s hι hinj hcent hπ hker hs hsec Φ
    have hπΦ : ∀ g z, π (s g * ι z) = g := by
      intro g z
      rw [hπ, hsec, (hker (ι z)).mpr ⟨z, rfl⟩, mul_one]
    have hπ1 : π 1 = 1 := by
      have h := hπ 1 1
      rw [mul_one] at h
      exact mul_left_cancel (a := π 1) (by rw [mul_one]; exact h.symm)
    have hπinv : ∀ a, π a⁻¹ = (π a)⁻¹ := fun a =>
      eq_inv_of_mul_eq_one_left (by rw [← hπ, inv_mul_cancel, hπ1])
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p₁ p₂
      show s (p₁.1 * p₂.1) * ι (p₁.2 * p₂.2) = s p₁.1 * ι p₁.2 * (s p₂.1 * ι p₂.2)
      rw [hs, hι, mul_assoc, mul_assoc, ← mul_assoc (s p₂.1) (ι p₁.2) (ι p₂.2),
        ← hcent p₁.2 (s p₂.1), mul_assoc (ι p₁.2)]
    · intro p₁ p₂ h
      have h' : s p₁.1 * ι p₁.2 = s p₂.1 * ι p₂.2 := h
      have e1 : p₁.1 = p₂.1 := by
        have h2 := congrArg π h'
        rw [hπΦ, hπΦ] at h2
        exact h2
      have e2 : p₁.2 = p₂.2 := by
        rw [e1] at h'
        exact hinj _ _ (mul_left_cancel h')
      exact Prod.ext e1 e2
    · intro m
      have hk : π ((s (π m))⁻¹ * m) = 1 := by
        rw [hπ, hπinv, hsec, inv_mul_cancel]
      obtain ⟨z, hz⟩ := (hker _).mp hk
      refine ⟨(π m, z), ?_⟩
      show s (π m) * ι z = m
      rw [hz, mul_inv_cancel_left]
    · intro ν detG hν hνι hνs p
      show ν (s p.1 * ι p.2) = 1 ↔ detG p.1 * (p.2 * p.2) = 1
      rw [hν, hνι, hνs]
  · intro K _
    have ext4 : ∀ A B : Mat4 K, (∀ i j : Fin 4, A i j = B i j) → A = B :=
      fun A B h => funext fun i => funext fun j => h i j
    refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (apply ext4
         intro i j
         rcases i with ⟨i, hi⟩
         rcases j with ⟨j, hj⟩
         interval_cases i <;> interval_cases j <;>
           simp [mat4Mul, mat4Add, mat4Zero, mat4One, hE1 K, hE2 K, hF1 K, hF2 K])
    · apply ext4
      intro i j
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;>
        simp [siegelEmbed, hEB K, mat2Smul, mat2One, mat2Det, mat4One]
    · intro g₁ g₂ l₁ l₂
      apply ext4
      intro i j
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;>
        simp [siegelEmbed, hEB K, mat2Smul, mat2Mul, mat2Det, mat4Mul] <;> ring
    · intro g lam
      apply ext4
      intro i j
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;>
        simp [siegelEmbed, evenRev, hEB K, mat2Smul, mat2Adj, mat2Det, mat4Mul, mat4Smul,
          mat4One] <;> ring
    · intro g lam
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (apply ext4
         intro i j
         rcases i with ⟨i, hi⟩
         rcases j with ⟨j, hj⟩
         interval_cases i <;> interval_cases j <;>
           simp [siegelEmbed, hEB K, mat2Smul, mat2Det, mat4Mul, mat4Add, mat4Smul,
             hE1 K, hE2 K, hF1 K, hF2 K] <;> ring)
    · intro A B g h lamInv hInv H1 H2 H3
      obtain ⟨Aa, Ab, Ac, Ad⟩ := A
      obtain ⟨Ba, Bb, Bc, Bd⟩ := B
      obtain ⟨ga, gb, gc, gd⟩ := g
      have hInv' : Aa * lamInv = 1 := hInv
      have e1 := congrFun (congrFun H1 ⟨1, by decide⟩) ⟨0, by decide⟩
      have e2 := congrFun (congrFun H1 ⟨2, by decide⟩) ⟨0, by decide⟩
      have e3 := congrFun (congrFun H1 ⟨0, by decide⟩) ⟨2, by decide⟩
      have e4 := congrFun (congrFun H1 ⟨3, by decide⟩) ⟨2, by decide⟩
      have e5 := congrFun (congrFun H2 ⟨1, by decide⟩) ⟨0, by decide⟩
      have e6 := congrFun (congrFun H2 ⟨2, by decide⟩) ⟨0, by decide⟩
      have e7 := congrFun (congrFun H3 ⟨3, by decide⟩) ⟨1, by decide⟩
      simp [mat4Mul, mat4Add, mat4Smul, hEB K, hE1 K, hE2 K] at e1 e2 e3 e4 e5 e6
      simp [mat4Mul, mat4Add, mat4Smul, hEB K, hF1 K, hF2 K] at e7
      have hBa : Ba = ga * Aa := by linear_combination e1
      have hBc : Bc = gc * Aa := by linear_combination e2
      have hAb : Ab = 0 := by linear_combination e3
      have hAd : Ad = ga * Bd - gc * Bb := by linear_combination e4
      have hBb : Bb = gb * Aa := by linear_combination e5
      have hBd : Bd = gd * Aa := by linear_combination e6
      have hAc : Ac = 0 := by linear_combination e7
      subst hBa
      subst hBc
      subst hAb
      subst hBb
      subst hBd
      subst hAc
      subst hAd
      refine ⟨?_, ?_⟩
      · apply ext4
        intro i j
        rcases i with ⟨i, hi⟩
        rcases j with ⟨j, hj⟩
        interval_cases i <;> interval_cases j <;>
          simp [siegelEmbed, hEB K, mat2Smul, mat2Det] <;> ring
      · intro g' lam' heq
        obtain ⟨a', b', c', d'⟩ := g'
        have f0 := congrFun (congrFun heq ⟨0, by decide⟩) ⟨0, by decide⟩
        have f1 := congrFun (congrFun heq ⟨1, by decide⟩) ⟨1, by decide⟩
        have f2 := congrFun (congrFun heq ⟨1, by decide⟩) ⟨2, by decide⟩
        have f3 := congrFun (congrFun heq ⟨2, by decide⟩) ⟨1, by decide⟩
        have f4 := congrFun (congrFun heq ⟨2, by decide⟩) ⟨2, by decide⟩
        simp [siegelEmbed, hEB K, mat2Smul] at f0 f1 f2 f3 f4
        have hl : lam' = Aa := by linear_combination f0
        subst hl
        have k1 : a' = ga := by linear_combination lamInv * f1 - (a' - ga) * hInv'
        have k2 : b' = gb := by linear_combination lamInv * f2 - (b' - gb) * hInv'
        have k3 : c' = gc := by linear_combination lamInv * f3 - (c' - gc) * hInv'
        have k4 : d' = gd := by linear_combination lamInv * f4 - (d' - gd) * hInv'
        subst k1
        subst k2
        subst k3
        subst k4
        exact ⟨rfl, rfl⟩
  · have key : ∀ n : ℕ, ∀ p q : ℤ, q.natAbs = n → q ≠ 0 → 2 * (p * p) ≠ q * q := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro p q hn hq h
        have hq2 : (2 : ℤ) ∣ q := (Int.prime_two.dvd_mul.mp ⟨p * p, h.symm⟩).elim id id
        obtain ⟨q', rfl⟩ := hq2
        have h2 : p * p = 2 * (q' * q') := by linarith
        have hp2 : (2 : ℤ) ∣ p := (Int.prime_two.dvd_mul.mp ⟨q' * q', h2⟩).elim id id
        obtain ⟨p', rfl⟩ := hp2
        have h3 : 2 * (p' * p') = q' * q' := by linarith
        have hq' : q' ≠ 0 := by
          rintro rfl
          exact hq (mul_zero 2)
        have hpos := Int.natAbs_pos.mpr hq'
        exact ih q'.natAbs (by
          rw [← hn, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
          omega) p' q' rfl hq' h3
    intro p q hq
    exact key q.natAbs p q rfl hq
  · intro K _ _ A B Ainv Binv _
    rintro ⟨c, hc, hne⟩
    have e := congrFun (congrFun hc ⟨1, by decide⟩) ⟨2, by decide⟩
    have h0 : c = 0 := by
      simpa [mat4Mul, mat4Smul, hEB K, hE1 K, hE2 K, hF2 K] using e.symm
    exact hne h0
  · intro K _ n
    have hPS : ∀ (n : ℕ) (t : Fin n → K) (s : Fin n → Bool),
        prodSelected n t s = ∏ i : Fin n, (if s i then t i else 1) := by
      intro n
      induction n with
      | zero =>
        intro t s
        show (1 : K) = ∏ i : Fin 0, (if s i then t i else 1)
        simp
      | succ n ih =>
        intro t s
        rw [Fin.prod_univ_castSucc]
        exact congrArg (· * (if s (Fin.last n) then t (Fin.last n) else 1))
          (ih (fun i => t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (fun i => s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
    have hPA : ∀ (n : ℕ) (t : Fin n → K), prodAll n t = ∏ i : Fin n, t i := by
      intro n
      induction n with
      | zero =>
        intro t
        show (1 : K) = ∏ i : Fin 0, t i
        simp
      | succ n ih =>
        intro t
        rw [Fin.prod_univ_castSucc]
        exact congrArg (· * t (Fin.last n)) (ih (fun i => t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
    have hmul : ∀ (t₁ t₂ : Fin n → K) (s : Fin n → Bool),
        prodSelected n t₁ s * prodSelected n t₂ s =
          prodSelected n (fun i => t₁ i * t₂ i) s := by
      intro t₁ t₂ s
      rw [hPS, hPS, hPS, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases h : s i = true
      · rw [if_pos h, if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg h, mul_one]
    have hcompl : ∀ (t : Fin n → K) (s : Fin n → Bool),
        prodSelected n t s * prodSelected n t (fun i => !s i) = prodAll n t := by
      intro t s
      rw [hPS, hPS, hPA, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases h : s i = true
      · rw [if_pos h, if_neg (by simp [h]), mul_one]
      · rw [if_neg h, if_pos (by simp [h]), one_mul]
    have hfalse : ∀ t : Fin n → K, prodSelected n t (fun _ => false) = 1 := by
      intro t
      rw [hPS]
      simp
    have hsingle : ∀ (t : Fin n → K) (j : Fin n),
        prodSelected n t (fun i => decide (i = j)) = t j := by
      intro t j
      rw [hPS]
      simp
    refine ⟨?_, ?_, ?_⟩
    · intro t₁ t₂ l₁ l₂ s
      show l₁ * prodSelected n t₁ s * (l₂ * prodSelected n t₂ s) =
        l₁ * l₂ * prodSelected n (fun i => t₁ i * t₂ i) s
      rw [← hmul]
      ring
    · intro t lam s
      show lam * prodSelected n t s * (lam * prodSelected n t (fun i => !s i)) =
        lam * lam * prodAll n t
      rw [← hcompl t s]
      ring
    · intro t₁ t₂ l₁ l₂ l₁Inv hinv heq
      have h0 : l₁ * prodSelected n t₁ (fun _ => false) =
          l₂ * prodSelected n t₂ (fun _ => false) := congrFun heq (fun _ => false)
      rw [hfalse, hfalse, mul_one, mul_one] at h0
      refine ⟨h0, funext fun j => ?_⟩
      have hj : l₁ * prodSelected n t₁ (fun i => decide (i = j)) =
          l₂ * prodSelected n t₂ (fun i => decide (i = j)) :=
        congrFun heq (fun i => decide (i = j))
      rw [hsingle, hsingle, ← h0] at hj
      linear_combination l₁Inv * hj - (t₁ j - t₂ j) * hinv
