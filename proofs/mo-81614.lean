import OMAStatements.S_mo_81614
import Mathlib

open OMA.S_mo_81614

namespace OMA.P_mo_81614

abbrev C := ℚ × ℚ

theorem mul_assoc (a b c : C) : cMul (cMul a b) c = cMul a (cMul b c) := by
  apply Prod.ext <;> dsimp [cMul] <;> ring
theorem mul_comm (a b : C) : cMul a b = cMul b a := by
  apply Prod.ext <;> dsimp [cMul] <;> ring
theorem mul_left_comm (a b c : C) : cMul a (cMul b c) = cMul b (cMul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem one_mul (a : C) : cMul cOne a = a := by
  apply Prod.ext <;> simp [cMul, cOne]
theorem mul_one (a : C) : cMul a cOne = a := by rw [mul_comm, one_mul]
theorem zero_mul (a : C) : cMul cZero a = cZero := by
  apply Prod.ext <;> simp [cMul, cZero]
theorem mul_zero (a : C) : cMul a cZero = cZero := by rw [mul_comm, zero_mul]
theorem zero_ne_one : cZero ≠ cOne := by decide_cbv
theorem inv_mul (a : C) (ha : a ≠ cZero) : cMul (cInv a) a = cOne := by
  have hn : cNorm a ≠ 0 := by
    intro h
    apply ha
    change a.1 ^ 2 - a.1 * a.2 + a.2 ^ 2 = 0 at h
    have h₂ : a.2 ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a.1 - a.2), sq_nonneg a.2]
    have h₂' : a.2 = 0 := by simpa using h₂
    apply Prod.ext
    · change a.1 = 0
      simpa [h₂'] using h
    · exact h₂'
  apply Prod.ext <;> dsimp [cMul, cInv, cOne] <;> field_simp <;> unfold cNorm <;> ring
theorem cancel (a b c : C) (ha : a ≠ cZero) (h : cMul a b = cMul a c) : b = c := by
  have hg := congrArg (cMul (cInv a)) h
  simpa only [← mul_assoc, inv_mul a ha, one_mul] using hg
theorem mul_ne (a b : C) (ha : a ≠ cZero) (hb : b ≠ cZero) : cMul a b ≠ cZero := by
  intro h
  exact hb (cancel a b cZero ha (h.trans (mul_zero a).symm))
theorem char_add_l (a b x : Fin 3) : char3 (a+b) x = cMul (char3 a x) (char3 b x) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> decide_cbv
theorem char_add_r (a x y : Fin 3) : char3 a (x+y) = cMul (char3 a x) (char3 a y) := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> decide_cbv
theorem char_lzero (a : Fin 3) : char3 0 a = cOne := by fin_cases a <;> decide_cbv
theorem char_rzero (a : Fin 3) : char3 a 0 = cOne := by fin_cases a <;> decide_cbv
theorem char_unit (a x : Fin 3) : cMul (char3 a x) (char3 (-a) x) = cOne := by
  rw [← char_add_l, add_neg_cancel, char_lzero]
theorem char_unit' (a x : Fin 3) : cMul (char3 a x) (char3 a (-x)) = cOne := by
  rw [← char_add_r, add_neg_cancel, char_rzero]
theorem char_detect_l (a : Fin 3) (h : char3 a 1 = cOne) : a = 0 := by
  fin_cases a <;> first | rfl | exact False.elim ((by decide_cbv : char3 _ 1 ≠ cOne) h)
theorem char_detect_r (a : Fin 3) (h : char3 1 a = cOne) : a = 0 := by
  fin_cases a <;> first | rfl | exact False.elim ((by decide_cbv : char3 1 _ ≠ cOne) h)

theorem shift (i : Fin 3) : schrodAct (cOne, -i, 0) (delta3 0) = delta3 i := by
  funext j
  fin_cases i <;> fin_cases j <;> decide_cbv
theorem expansion (f : Fin 3 → C) :
    vAdd (vAdd (vSmul (f 0) (delta3 0)) (vSmul (f 1) (delta3 1))) (vSmul (f 2) (delta3 2)) = f := by
  funext j
  have h02 : (0 : Fin 3) ≠ 2 := by decide_cbv
  have h12 : (1 : Fin 3) ≠ 2 := by decide_cbv
  have h22 : (⟨2, by decide_cbv⟩ : Fin 3) = 2 := by decide_cbv
  fin_cases j <;> apply Prod.ext <;>
    norm_num [vAdd, vSmul, delta3, cMul, cAdd, cOne, cZero, h02, h12, Ne.symm h02, Ne.symm h12, h22]
theorem projector (f : Fin 3 → C) :
    vAdd (vAdd f (schrodAct h3Tau f)) (schrodAct h3Tau (schrodAct h3Tau f)) =
      vSmul (cMul (3, 0) (f 0)) (delta3 0) := by
  funext j
  fin_cases j <;> apply Prod.ext <;>
    norm_num [vAdd, vSmul, schrodAct, h3Tau, delta3, char3, cOne, cZero, cOmega, cMul, cAdd] <;> ring
theorem fixed (f : Fin 3 → C) (h : schrodAct h3Tau f = f) : f = vSmul (f 0) (delta3 0) := by
  have hp := projector f
  rw [h, h] at hp
  funext j
  have hh := congrFun hp j
  fin_cases j <;> apply Prod.ext <;>
    norm_num [vAdd, vSmul, delta3, cMul, cAdd, cOne, cZero] at hh ⊢ <;>
    first | rfl | linarith [hh.1, hh.2]

theorem sub_zero (a b : C) (h : cSub a b = cZero) : a = b := by
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h)) (sub_eq_zero.mp (congrArg Prod.snd h))
theorem sub_self (a : C) : cSub a a = cZero := by
  apply Prod.ext <;> simp [cSub, cZero]
theorem square_zero (a : C) (h : cMul a a = cZero) : a = cZero := by
  by_contra ha
  exact mul_ne a a ha ha h
theorem pair_coeffs (c : Fin 10 → C)
    (hp : ∀ x y z, evalCubic c x (cMul cOmega y) (cMul (cMul cOmega cOmega) z) = evalCubic c x y z) :
    c 3 = cZero ∧ c 4 = cZero ∧ c 5 = cZero ∧ c 6 = cZero ∧ c 7 = cZero ∧ c 8 = cZero := by
  have h₁ := hp cOne cOne cZero
  have h₂ := hp cOne (-1, 0) cZero
  have h₃ := hp cZero cOne cOne
  have h₄ := hp cZero cOne (-1, 0)
  have h₅ := hp cOne cZero cOne
  have h₆ := hp cOne cZero (-1, 0)
  rw [Prod.mk.injEq] at h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨h₁a, h₁b⟩ := h₁
  obtain ⟨h₂a, h₂b⟩ := h₂
  obtain ⟨h₃a, h₃b⟩ := h₃
  obtain ⟨h₄a, h₄b⟩ := h₄
  obtain ⟨h₅a, h₅b⟩ := h₅
  obtain ⟨h₆a, h₆b⟩ := h₆
  norm_num [evalCubic, cAdd, cMul, cCube, cOne, cZero, cOmega] at h₁a h₁b h₂a h₂b h₃a h₃b h₄a h₄b h₅a h₅b h₆a h₆b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Prod.ext <;> change _ = (0 : ℚ) <;> linarith

end OMA.P_mo_81614

open OMA.P_mo_81614

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_81614.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a,t,l⟩ ⟨b,u,m⟩ ⟨c,v,n⟩
    simp only [h3Mul, char_add_l, char_add_r, Prod.mk.injEq, add_assoc, and_true]
    simp only [OMA.P_mo_81614.mul_assoc, OMA.P_mo_81614.mul_comm, OMA.P_mo_81614.mul_left_comm]
  · rintro ⟨a,t,l⟩
    simp [h3Mul, h3One, char_lzero, char_rzero, OMA.P_mo_81614.one_mul, OMA.P_mo_81614.mul_one]
  · rintro ⟨a,t,l⟩ ha
    have hi := inv_mul a ha
    have hi' : cMul a (cInv a) = cOne := (OMA.P_mo_81614.mul_comm ..).trans hi
    have hh : cMul (cMul (cInv a) (char3 l t)) a = char3 l t := by
      rw [OMA.P_mo_81614.mul_comm (cInv a) _, OMA.P_mo_81614.mul_assoc, hi, OMA.P_mo_81614.mul_one]
    simp only [h3Mul, h3Inv, h3One, ← OMA.P_mo_81614.mul_assoc, hi, hi', hh,
      OMA.P_mo_81614.one_mul, char_unit, char_unit', add_neg_cancel, neg_add_cancel, and_self, true_and]
  · decide_cbv
  · rintro ⟨a,t,l⟩ ha
    constructor
    · intro h
      have hone : cOne ≠ cZero := Ne.symm zero_ne_one
      have ht := congrArg Prod.fst (h h3Tau hone)
      have hl := congrArg Prod.fst (h h3Sigma hone)
      simp only [h3Mul, h3Tau, h3Sigma, char_rzero, char_lzero, OMA.P_mo_81614.one_mul, OMA.P_mo_81614.mul_one] at ht hl
      exact ⟨char_detect_r t (cancel a _ _ ha (ht.trans (OMA.P_mo_81614.mul_one a).symm)),
        char_detect_l l (cancel a _ _ ha (hl.symm.trans (OMA.P_mo_81614.mul_one a).symm))⟩
    · rintro ⟨rfl,rfl⟩ ⟨b,u,m⟩ _
      simp [h3Mul, char_lzero, char_rzero, OMA.P_mo_81614.mul_one, OMA.P_mo_81614.mul_comm]
  · rintro ⟨a,t,l⟩ ⟨b,u,m⟩ f
    funext x
    simp only [h3Mul, schrodAct, char_add_l, char_add_r, add_assoc, add_left_comm u t,
      OMA.P_mo_81614.mul_assoc, OMA.P_mo_81614.mul_comm, OMA.P_mo_81614.mul_left_comm]
  · intro f
    funext x
    simp [schrodAct, h3One, char_lzero, OMA.P_mo_81614.one_mul]
  · intro g c f₁ f₂
    funext x
    apply Prod.ext <;> dsimp [schrodAct, vAdd, vSmul, cMul, cAdd] <;> ring
  · refine ⟨?_, ?_, ?_⟩ <;> funext x <;> fin_cases x <;> decide_cbv
  · refine ⟨?_, ?_, ?_⟩ <;> funext x <;> fin_cases x <;> decide_cbv
  · rintro W hadd hsm hm ⟨f,hf,i,hi⟩ v
    let g := schrodAct (cOne, i, 0) f
    have hg : W g := hm _ _ hf
    have hg0 : g 0 ≠ cZero := by simpa [g, schrodAct, char_lzero, OMA.P_mo_81614.one_mul] using hi
    have hp := hadd _ _ (hadd _ _ hg (hm h3Tau _ hg)) (hm h3Tau _ (hm h3Tau _ hg))
    rw [projector] at hp
    have hn : (3, 0) ≠ cZero := by decide_cbv
    have hb := hsm (cInv (cMul (3, 0) (g 0))) _ hp
    have hbase : W (delta3 0) := by
      convert hb using 1
      funext j
      simp [vSmul, ← OMA.P_mo_81614.mul_assoc, inv_mul _ (mul_ne _ _ hn hg0), OMA.P_mo_81614.one_mul]
    have hd (j : Fin 3) : W (delta3 j) := shift j ▸ hm _ _ hbase
    rw [← expansion v]
    exact hadd _ _ (hadd _ _ (hsm _ _ (hd 0)) (hsm _ _ (hd 1))) (hsm _ _ (hd 2))
  · intro T ha hb hs ht
    have just0 : schrodAct h3Tau (delta3 0) = delta3 0 := by funext x; fin_cases x <;> decide_cbv
    let k := T (delta3 0) 0
    have h0 : T (delta3 0) = vSmul k (delta3 0) :=
      fixed _ ((ht _).symm.trans (congrArg T just0))
    have h02 : schrodAct h3Sigma (delta3 0) = delta3 2 := by funext x; fin_cases x <;> decide_cbv
    have h21 : schrodAct h3Sigma (delta3 2) = delta3 1 := by funext x; fin_cases x <;> decide_cbv
    have hc (j : Fin 3) : schrodAct h3Sigma (vSmul k (delta3 j)) =
        vSmul k (schrodAct h3Sigma (delta3 j)) := by
      funext x
      simp only [schrodAct, vSmul, OMA.P_mo_81614.mul_assoc, OMA.P_mo_81614.mul_left_comm]
    have h2 : T (delta3 2) = vSmul k (delta3 2) := by rw [← h02, hs, h0, hc]
    have h1 : T (delta3 1) = vSmul k (delta3 1) := by rw [← h21, hs, h2, hc]
    refine ⟨k, fun f => ?_⟩
    have hh := congrArg T (expansion f)
    rw [ha, ha, hb, hb, hb, h0, h1, h2] at hh
    rw [← hh]
    funext x
    have he := congrFun (expansion f) x
    change _ = cMul k (f x)
    rw [← he]
    apply Prod.ext <;> dsimp [vAdd, vSmul, cAdd, cMul] <;> ring
  · intro a b x y z
    constructor <;> apply Prod.ext <;> dsimp [hesseCubic, cMul, cCube, cAdd, cOmega] <;> ring
  · intro c hs hp
    obtain ⟨h3,h4,h5,h6,h7,h8⟩ := pair_coeffs c hp
    have h01 : c 1 = c 0 := by
      have h := hs cOne cZero cZero
      simpa [evalCubic, cMul, cAdd, cCube, cOne, cZero] using h
    have h12 : c 2 = c 1 := by
      have h := hs cZero cOne cZero
      simpa [evalCubic, cMul, cAdd, cCube, cOne, cZero] using h
    refine ⟨c 0, c 9, fun x y z => ?_⟩
    simp only [evalCubic, h3,h4,h5,h6,h7,h8,h12,h01,OMA.P_mo_81614.zero_mul]
    apply Prod.ext <;> dsimp [hesseCubic, cMul, cAdd, cZero] <;> ring
  · intro lam
    constructor
    · rintro ⟨x,y,z,hn,hx,hy,hz⟩
      have ex := sub_zero _ _ hx
      have ey := sub_zero _ _ hy
      have ez := sub_zero _ _ hz
      have nonzero (a b c : C) (h : a ≠ cZero ∨ b ≠ cZero ∨ c ≠ cZero)
          (hb : cMul b b = cMul lam (cMul c a))
          (hc : cMul c c = cMul lam (cMul a b)) : a ≠ cZero := by
        intro h0
        rw [h0, OMA.P_mo_81614.mul_zero, OMA.P_mo_81614.mul_zero] at hb
        rw [h0, OMA.P_mo_81614.zero_mul, OMA.P_mo_81614.mul_zero] at hc
        exact h.elim (fun h => h h0) (fun h => h.elim (fun h => h (square_zero _ hb)) (fun h => h (square_zero _ hc)))
      have nx := nonzero x y z hn ey ez
      have ny := nonzero y z x (hn.elim (fun h => Or.inr (Or.inr h)) fun h => h.elim Or.inl (Or.inr ∘ Or.inl)) ez ex
      have nz := nonzero z x y (hn.elim (Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr) Or.inl) ex ey
      let p := cMul x (cMul y z)
      apply cancel (cMul p p) _ _ (mul_ne _ _ (mul_ne _ _ nx (mul_ne _ _ ny nz)) (mul_ne _ _ nx (mul_ne _ _ ny nz)))
      rw [OMA.P_mo_81614.mul_one]
      calc
        cMul (cMul p p) (cCube lam) = cMul (cMul lam (cMul y z)) (cMul (cMul lam (cMul z x)) (cMul lam (cMul x y))) := by
          simp only [p, cCube, OMA.P_mo_81614.mul_assoc, OMA.P_mo_81614.mul_comm, OMA.P_mo_81614.mul_left_comm]
        _ = cMul (cMul x x) (cMul (cMul y y) (cMul z z)) := by rw [← ex, ← ey, ← ez]
        _ = cMul p p := by simp only [p, OMA.P_mo_81614.mul_assoc, OMA.P_mo_81614.mul_comm, OMA.P_mo_81614.mul_left_comm]
    · intro h
      have hl : cMul lam (cMul lam lam) = cOne := h
      have hh : cMul (cMul lam lam) (cMul lam lam) = lam := by
        rw [OMA.P_mo_81614.mul_assoc, ← cCube, h, OMA.P_mo_81614.mul_one]
      refine ⟨cOne,cOne,cMul lam lam,Or.inl (Ne.symm zero_ne_one),?_,?_,?_⟩
      · simp [OMA.P_mo_81614.one_mul, hl, OMA.P_mo_81614.sub_self]
      · simp [OMA.P_mo_81614.mul_one, hl, OMA.P_mo_81614.sub_self]
      · simp [OMA.P_mo_81614.one_mul, OMA.P_mo_81614.mul_one, hh, OMA.P_mo_81614.sub_self]
