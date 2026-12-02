import OMAStatements.S_mo_66816

namespace OMA.P_mo_66816

open OMA.S_mo_66816 Polynomial

private noncomputable def quadratic (a b : ℤ) : ℤ[X] := C a * X^2 + C b

private lemma quad_irred {a b : ℤ} (ha : 0<a) (hb : 0<b) :
    Irreducible ((quadratic a b).map (Int.castRingHom ℚ)) := by
  simp only [quadratic, Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    map_C,map_X,Int.coe_castRingHom]
  have ha' : 0 < (a:ℚ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (C (a:ℚ) * X^2 + C (b:ℚ)).natDegree = 2 := by compute_degree! <;> omega
    exact Finset.mem_Icc.mpr ⟨by rw [h]; decide,by rw [h]; decide⟩
  · intro x
    simp only [IsRoot,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    positivity

private lemma fixed {n : ℤ} (hn : 1<n) (H : hypothesisH) (B : ℤ) :
    ∃ p q : ℤ, B < p ∧ B < q ∧ friends p q n := by
  let f : Bool → ℤ[X] := fun i => if i then quadratic 1 n else quadratic n 1
  have hir i : Irreducible ((f i).map (Int.castRingHom ℚ)) := by
    cases i <;> apply quad_irred <;> omega
  have hadm (ℓ : ℕ) (hℓ : ℓ.Prime) :
      ∃ r : ZMod ℓ, ∀ i, (f i).eval₂ (Int.castRingHom _) r ≠ 0 := by
    let : Fact ℓ.Prime := ⟨hℓ⟩
    by_cases h : (n : ZMod ℓ) = 0
    · refine ⟨1,fun i => ?_⟩
      cases i <;> simp [f,quadratic,h]
    · refine ⟨0,fun i => ?_⟩
      cases i <;> simp [f,quadratic,h]
  obtain ⟨t,ht,hp⟩ := H Bool f hir hadm (max 2 B)
  have ht1 : 2<t := (le_max_left ..).trans_lt ht
  have htB := (le_max_right ..).trans_lt ht
  have hp₁ := hp true
  have hp₂ := hp false
  simp [f,quadratic] at hp₁ hp₂
  have ht2 : t < t^2 := by nlinarith [mul_pos (by omega : 0<t) (by omega : 0<t-1)]
  have hdiff : t^2+n < 1+n*t^2 := by
    nlinarith [mul_pos (by omega : 0<n-1) (by omega : 0<t^2-1)]
  exact ⟨t^2+n,1+n*t^2,by omega,by omega,hn,by omega,hp₁,by omega,
    by simpa [add_comm] using hp₂,hdiff.ne,t,1,by omega,by decide,by ring,by ring⟩

private noncomputable def line (s : ℤ) : ℤ[X] := C (s^2) * X + C (1-s^4)

private noncomputable def family {k : ℕ} (s : Fin k → ℤ) : Option (Fin k) → ℤ[X]
  | none => X
  | some i => line (s i)

private lemma line_irred {s : ℤ} (hs : 0 < s) :
    Irreducible ((line s).map (Int.castRingHom ℚ)) := by
  simp [line]
  apply irreducible_of_degree_eq_one
  have h : (s:ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  compute_degree! <;> omega

private lemma local_lines {k : ℕ} (s : Fin k → ℤ)
    (hs : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ≤ k+1 → ∀ i, (s i : ZMod ℓ) = 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ r : ZMod ℓ, ∀ i, (family s i).eval₂ (Int.castRingHom _) r ≠ 0 := by
  classical
  let : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases h : ℓ ≤ k+1
  · refine ⟨1,fun i => ?_⟩
    cases i with
    | none => simp [family]
    | some i => simp [family,line,hs ℓ hℓ h i]
  · let bad : Option (Fin k) → ZMod ℓ
          | none => 0
          | some i => ((s i : ZMod ℓ)^4-1)/(s i : ZMod ℓ)^2
    have hc : (Finset.univ.image bad).card < (Finset.univ : Finset (ZMod ℓ)).card := by
      calc
        _ ≤ (Finset.univ : Finset (Option (Fin k))).card := Finset.card_image_le
        _ < _ := by simpa [ZMod.card] using (lt_of_not_ge h)
    obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hr' (i) : r ≠ bad i := fun he => hr (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    refine ⟨r,fun i => ?_⟩
    cases i with
    | none => simpa [family,bad] using hr' none
    | some i =>
      simp only [family,line,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,
        Int.coe_castRingHom,Int.cast_pow,Int.cast_sub,Int.cast_one]
      by_cases hi : (s i : ZMod ℓ) = 0
      · simp [hi]
      · intro he
        apply hr' (some i)
        dsimp [bad]
        apply (eq_div_iff (pow_ne_zero _ hi)).2
        linear_combination he

private lemma many (H : hypothesisH) (k : ℕ) (B : ℤ) :
    ∃ p : ℤ, B < p ∧ 1 < p ∧ Prime p ∧
      ∃ q n : Fin k → ℤ, Function.Injective q ∧ Function.Injective n ∧
        ∀ i, friends p (q i) (n i) := by
  let D : ℤ := (k+1).factorial
  let s (i : Fin k) : ℤ := D*(i.val+2)
  let R : ℤ := D*(k+2)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.factorial_pos (k+1)
  have hs (i) : 1 < s i := by
    dsimp [s]; nlinarith [mul_nonneg (show 0 ≤ D-1 by omega) (show 0 ≤ (i.val:ℤ)+2 by positivity)]
  have hR (i : Fin k) : s i ≤ R := by
    apply mul_le_mul_of_nonneg_left _ hD.le
    exact_mod_cast Nat.add_le_add_right i.isLt.le 2
  have ha (i : Fin k) : (s i)^2 ≤ R^2 := by
    have h := hR i
    have hs' := hs i
    exact pow_le_pow_left₀ (by omega) h 2
  have hsq : Function.Injective (fun i => (s i)^2) := by
    intro i j he
    have hi := hs i
    have hj := hs j
    have hij : s i = s j := by nlinarith [sq_nonneg (s i-s j)]
    have hv := mul_left_cancel₀ hD.ne' hij
    apply Fin.ext
    omega
  have hir i : Irreducible ((family s i).map (Int.castRingHom ℚ)) := by
    cases i with
    | none => simpa [family] using (irreducible_X (R := ℚ))
    | some i => exact line_irred (by linarith [hs i])
  have hsmall (ℓ : ℕ) (hp : ℓ.Prime) (hℓ : ℓ ≤ k+1) (i : Fin k) : (s i : ZMod ℓ) = 0 := by
    have hz : (((k+1).factorial : ℕ) : ZMod ℓ) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ _).2 (Nat.dvd_factorial hp.pos hℓ)
    simp [s,D,hz]
  obtain ⟨p,hp,hpr⟩ := H _ (family s) hir (local_lines s hsmall) (max B (3*R^2+3))
  have hpB := (le_max_left ..).trans_lt hp
  have hlarge := (le_max_right ..).trans_lt hp
  have pp : Prime p := by simpa [family] using hpr none
  let q (i : Fin k) := (s i)^2*p + (1-(s i)^4)
  let n (i : Fin k) := p - (s i)^2
  have hiq : Function.Injective q := by
    intro i j he
    have hf : ((s i)^2-(s j)^2)*(p-((s i)^2+(s j)^2)) = 0 := by
      dsimp [q] at he
      linear_combination he
    rcases mul_eq_zero.mp hf with hh|hh
    · exact hsq (sub_eq_zero.mp hh)
    · exfalso
      linarith [ha i,ha j,sq_nonneg R]
  refine ⟨p,hpB,by nlinarith [sq_nonneg R],pp,q,n,hiq,?_,?_⟩
  · intro i j he; apply hsq
    dsimp [n] at he
    linarith
  · intro i
    have hsi := hs i
    have hai := ha i
    have hn : 1 < n i := by dsimp [n]; nlinarith [sq_nonneg R]
    have hqi : p < q i := by
      dsimp [q]
      have h1 : 0 < (s i)^2-1 := by nlinarith
      have h2 : 0 < p-((s i)^2+1) := by nlinarith [sq_nonneg R]
      nlinarith [mul_pos h1 h2]
    have hprime : Prime (q i) := by simpa [q,family,line] using hpr (some i)
    exact ⟨hn,by nlinarith [sq_nonneg R],pp,by nlinarith [sq_nonneg R],hprime,
      hqi.ne,s i,1,by omega,by decide,by dsimp [n]; ring,by dsimp [q,n]; ring⟩

end OMA.P_mo_66816

open OMA.P_mo_66816 in
theorem OMA.solution : type_of% @OMA.S_mo_66816.main := by
  intro H
  exact ⟨fun _ hn => fixed hn H,many H⟩

