import OMAStatements.S_mo_324831
import Mathlib

open OMA.S_mo_324831
open scoped BigOperators

namespace OMA.P_mo_324831

lemma e₁_entry {K : Type} [CommRing K] (i j : Fin 4) :
    cliffE1 (K := K) i j = if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma e₂_entry {K : Type} [CommRing K] (i j : Fin 4) :
    cliffE2 (K := K) i j = if i = 2 ∧ j = 0 then 1 else if i = 3 ∧ j = 1 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma f₁_entry {K : Type} [CommRing K] (i j : Fin 4) :
    cliffF1 (K := K) i j = if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma f₂_entry {K : Type} [CommRing K] (i j : Fin 4) :
    cliffF2 (K := K) i j = if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma block_entry {K : Type} [CommRing K] (A B : Mat2 K) (i j : Fin 4) :
    evenBlock A B i j =
      if i = 0 ∧ j = 0 then A.a else if i = 0 ∧ j = 3 then A.b else
      if i = 3 ∧ j = 0 then A.c else if i = 3 ∧ j = 3 then A.d else
      if i = 1 ∧ j = 1 then B.a else if i = 1 ∧ j = 2 then B.b else
      if i = 2 ∧ j = 1 then B.c else if i = 2 ∧ j = 2 then B.d else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma cancel_factor {K : Type} [CommRing K] {a b x y : K}
    (h : a * b = 1) (e : a * x = a * y) : x = y := by
  have hb : b * a = 1 := by rwa [mul_comm]
  simpa only [← mul_assoc, hb, one_mul] using congrArg (b * ·) e

lemma selected_product {K : Type} [CommRing K] (n : Nat) (t : Fin n → K)
    (s : Fin n → Bool) : prodSelected n t s = ∏ i, if s i then t i else 1 := by
  induction n with
  | zero => simp [prodSelected]
  | succ n ih =>
    rw [prodSelected, Fin.prod_univ_castSucc, ih]
    rfl

lemma all_product {K : Type} [CommRing K] (n : Nat) (t : Fin n → K) :
    prodAll n t = ∏ i, t i := by
  induction n with
  | zero => simp [prodAll]
  | succ n ih =>
    rw [prodAll, Fin.prod_univ_castSucc, ih]
    rfl

lemma int_square (p q : ℤ) (hq : q ≠ 0) : 2 * (p * p) ≠ q * q := by
  intro h
  have hp : p ≠ 0 := by
    intro e
    subst p
    simp [hq] at h
  apply (irrational_sqrt_ratCast_iff_of_nonneg (q := 2) (by norm_num)).mp
    (by simpa using irrational_sqrt_two)
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have h' : 2 * ((p : ℚ) * p) = (q : ℚ) * q := by exact_mod_cast h
  refine ⟨(q : ℚ) / p, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hp' hp')]
  exact h'

end OMA.P_mo_324831

open OMA.P_mo_324831

set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_mo_324831.main := by
  refine ⟨?_, ?_, int_square, ?_, ?_⟩
  · intro G Z M _ _ _ ι π s hi hii hc hπ hk hs hsec
    dsimp
    have hz (z : Z) : π (ι z) = 1 := (hk _).2 ⟨z, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q
      rw [hs, hi]
      calc
        _ = s p.1 * (s q.1 * ι p.2) * ι q.2 := by simp only [mul_assoc]
        _ = s p.1 * (ι p.2 * s q.1) * ι q.2 := by rw [hc p.2 (s q.1)]
        _ = _ := by simp only [mul_assoc]
    · rintro ⟨g, z⟩ ⟨g', z'⟩ e
      dsimp at e
      have eg : g = g' := by
        simpa only [hπ, hsec, hz, mul_one] using congrArg π e
      subst g'
      rw [hii _ _ (mul_left_cancel e)]
    · intro m
      have hm : π ((s (π m))⁻¹ * m) = 1 := by
        rw [← mul_eq_left (a := π (s (π m))), ← hπ, ← mul_assoc,
          mul_inv_cancel, one_mul, hsec]
      obtain ⟨z, hz'⟩ := (hk _).1 hm
      exact ⟨(π m, z), by dsimp; rw [hz', ← mul_assoc, mul_inv_cancel, one_mul]⟩
    · intro ν detG hν hz' hg p
      rw [hν, hg, hz']
  · intro K _
    refine ⟨?_, ?_, ?_⟩
    · repeat' constructor
      all_goals
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [mat4Mul, mat4Add, mat4Zero, mat4One, e₁_entry, e₂_entry, f₁_entry, f₂_entry, Fin.ext_iff] <;>
          decide
    · refine ⟨?_, ?_, ?_, ?_⟩
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp [siegelEmbed, block_entry, mat2One, mat2Smul, mat2Det, mat4One, Fin.ext_iff] <;> decide
      · intro g₁ g₂ l₁ l₂
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [mat4Mul, siegelEmbed, block_entry, mat2Mul, mat2Smul, mat2Det, Fin.ext_iff] <;> ring
      · intro g lam
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [mat4Mul, siegelEmbed, evenRev, block_entry, mat2Adj, mat2Smul, mat2Det,
            mat4Smul, mat4One, Fin.ext_iff] <;> ring
      · intro g lam
        refine ⟨?_, ?_, ?_, ?_⟩
        all_goals
          funext i j
          fin_cases i <;> fin_cases j <;>
            simp [mat4Mul, mat4Add, mat4Smul, siegelEmbed, block_entry, mat2Smul, mat2Det,
              e₁_entry, e₂_entry, f₁_entry, f₂_entry, Fin.ext_iff] <;> ring
    · intro A B g h li hu he₁ he₂ hf₁
      have get (X Y : Mat4 K) (e : X = Y) (i j : Fin 4) : X i j = Y i j :=
        congrArg (fun M : Mat4 K => M i j) e
      have hab : A.b = 0 := by
        have e := get _ _ he₁ 0 2
        change A.a * 0 + 0 * 0 + 0 * 0 + A.b * 1 =
          (g.a * 0 + g.c * 0) * 0 + (g.a * 0 + g.c * 0) * B.b +
          (g.a * 0 + g.c * 0) * B.d + (g.a * 0 + g.c * 0) * 0 at e
        simpa using e
      have hac : A.c = 0 := by
        have e := get _ _ hf₁ 3 1
        change A.c * 1 + 0 * 0 + 0 * 0 + A.d * 0 =
          (h.a * 0 + h.c * 0) * 0 + (h.a * 0 + h.c * 0) * B.a +
          (h.a * 0 + h.c * 0) * B.c + (h.a * 0 + h.c * 0) * 0 at e
        simpa using e
      have hba : B.a = g.a * A.a := by
        have e := get _ _ he₁ 1 0
        change 0 * 0 + B.a * 1 + B.b * 0 + 0 * 0 =
          (g.a * 1 + g.c * 0) * A.a + (g.a * 0 + g.c * 0) * 0 +
          (g.a * 0 + g.c * 0) * 0 + (g.a * 0 + g.c * 0) * A.c at e
        simpa using e
      have hbc : B.c = g.c * A.a := by
        have e := get _ _ he₁ 2 0
        change 0 * 0 + B.c * 1 + B.d * 0 + 0 * 0 =
          (g.a * 0 + g.c * 1) * A.a + (g.a * 0 + g.c * 0) * 0 +
          (g.a * 0 + g.c * 0) * 0 + (g.a * 0 + g.c * 0) * A.c at e
        simpa using e
      have hbb : B.b = g.b * A.a := by
        have e := get _ _ he₂ 1 0
        change 0 * 0 + B.a * 0 + B.b * 1 + 0 * 0 =
          (g.b * 1 + g.d * 0) * A.a + (g.b * 0 + g.d * 0) * 0 +
          (g.b * 0 + g.d * 0) * 0 + (g.b * 0 + g.d * 0) * A.c at e
        simpa using e
      have hbd : B.d = g.d * A.a := by
        have e := get _ _ he₂ 2 0
        change 0 * 0 + B.c * 0 + B.d * 1 + 0 * 0 =
          (g.b * 0 + g.d * 1) * A.a + (g.b * 0 + g.d * 0) * 0 +
          (g.b * 0 + g.d * 0) * 0 + (g.b * 0 + g.d * 0) * A.c at e
        simpa using e
      have had : A.d = A.a * mat2Det g := by
        have e := get _ _ he₁ 3 2
        change A.c * 0 + 0 * 0 + 0 * 0 + A.d * 1 =
          (g.a * 0 + g.c * 0) * 0 + (g.a * 0 + g.c * (-1)) * B.b +
          (g.a * 1 + g.c * 0) * B.d + (g.a * 0 + g.c * 0) * 0 at e
        simp [hbb, hbd] at e
        rw [e, mat2Det]
        ring
      have e : evenBlock A B = siegelEmbed g A.a := by
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [block_entry, Fin.ext_iff, siegelEmbed, mat2Smul, hab, hac, had, hba, hbb, hbc, hbd, mul_comm]
      refine ⟨e, ?_⟩
      intro g' l' ee
      rw [e] at ee
      have el : l' = A.a := get _ _ ee 0 0
      subst l'
      refine ⟨rfl, ?_⟩
      have ea : g'.a = g.a := cancel_factor hu (get _ _ ee 1 1)
      have eb : g'.b = g.b := cancel_factor hu (get _ _ ee 1 2)
      have ec : g'.c = g.c := cancel_factor hu (get _ _ ee 2 1)
      have ed : g'.d = g.d := cancel_factor hu (get _ _ ee 2 2)
      cases g
      cases g'
      simp_all
  · intro K _ _ A B Ai Bi _ ⟨c, e, hc⟩
    apply hc
    have h := congrArg (fun X : Mat4 K => X ⟨1, by decide⟩ ⟨2, by decide⟩) e
    simpa [mat4Mul, mat4Smul, block_entry, e₁_entry, e₂_entry, f₂_entry, Fin.ext_iff]
      using h.symm
  · intro K _ n
    simp only [torusEmbed, selected_product, all_product]
    refine ⟨?_, ?_, ?_⟩
    · intro t u l m s
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      cases s i <;> simp
    · intro t l s
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      cases s i <;> simp
    · intro t u l m li hu e
      have el : l = m := by simpa [torusEmbed, selected_product] using congrFun e (fun _ => false)
      subst m
      refine ⟨rfl, funext fun i => cancel_factor hu ?_⟩
      simpa [torusEmbed, selected_product] using congrFun e (fun j => decide (j = i))
