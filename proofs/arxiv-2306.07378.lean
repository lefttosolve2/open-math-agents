import OMAStatements.S_arxiv_2306_07378
import Mathlib.Tactic

open OMA.S_arxiv_2306_07378

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07378.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a β c z hn ha hb hd
    have h1 : deriv (fun w => (β w)⁻¹) z = -deriv β z / β z ^ 2 :=
      deriv_fun_inv'' hb hn
    have h2 : deriv (fun w => (a w - deriv β w / β w) / β w) z =
        ((deriv a z - (deriv (deriv β) z * β z - deriv β z * deriv β z) /
          β z ^ 2) * β z - (a z - deriv β z / β z) * deriv β z) / β z ^ 2 := by
      have hdiv : deriv (fun w => deriv β w / β w) z =
          (deriv (deriv β) z * β z - deriv β z * deriv β z) / β z ^ 2 :=
        deriv_fun_div hd hb hn
      have hsub : deriv (fun w => a w - deriv β w / β w) z =
          deriv a z - deriv (fun w => deriv β w / β w) z :=
        deriv_fun_sub ha (hd.div hb hn)
      have hout : deriv (fun w => (a w - deriv β w / β w) / β w) z =
          (deriv (fun w => a w - deriv β w / β w) z * β z -
            (a z - deriv β z / β z) * deriv β z) / β z ^ 2 :=
        deriv_fun_div (ha.sub (hd.div hb hn)) hb hn
      rw [hout, hsub, hdiv]
    simp only [operGauge, operPotential, matDet, matAdd, matMul, matAdj,
      matDeriv, sl2, operMat, h1, h2, deriv_const, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hn] <;> ring
  · intro G Gz Gt Gzt L Lt M Mz h
    dsimp only
    let C := matMul (matAdd (matMul G (matComm L M))
      (matSub (matMul Gz M) (matMul Gt L))) (matAdj G)
    simp only [matDet] at h
    simp only [matMul, matAdd, matSub, matSmul, matComm, matAdj, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (norm := (simp only [C, matMul, matAdd, matSub, matComm, matAdj]; ring)) C.1 * h
    · linear_combination (norm := (simp only [C, matMul, matAdd, matSub, matComm, matAdj]; ring)) C.2.1 * h
    · linear_combination (norm := (simp only [C, matMul, matAdd, matSub, matComm, matAdj]; ring)) C.2.2.1 * h
    · linear_combination (norm := (simp only [C, matMul, matAdd, matSub, matComm, matAdj]; ring)) C.2.2.2 * h
  · intro a b c m₁ m₂ m₃ t ha hb hc h
    have ha' := congrArg Prod.fst h
    have hb' := congrArg (fun x : Mat2 => x.2.1) h
    have hc' := congrArg (fun x : Mat2 => x.2.2.1) h
    simp only [matDeriv, matComm, matSub, matMul, sl2] at ha' hb' hc'
    simp only [matDet, sl2]
    have dd : deriv (fun s => -(a s * -a s - b s * c s)) t =
        -(deriv a t * -a t + a t * -deriv a t -
          (deriv b t * c t + b t * deriv c t)) :=
      ((ha.hasDerivAt.mul ha.hasDerivAt.neg).sub
        (hb.hasDerivAt.mul hc.hasDerivAt)).neg.deriv
    rw [dd, ha', hb', hc']
    ring
  · intro H q p hn
    dsimp only
    have iq := hasDerivAt_id' q
    have ip := hasDerivAt_id' p
    have aq : deriv (fun x : ℂ => -x * p) q = -1 * p :=
      (iq.neg.mul_const p).deriv
    have ap : deriv (fun y : ℂ => -q * y) p = -q * 1 :=
      (ip.const_mul (-q)).deriv
    have bq := iq.deriv
    have bp : deriv (fun _ : ℂ => q) p = 0 := deriv_const p q
    have cq : deriv (fun x : ℂ => (H - x ^ 2 * p ^ 2) / x) q =
        (((0 - 2 * q ^ (2 - 1 : ℕ) * 1 * p ^ 2) * q -
          (H - q ^ 2 * p ^ 2) * 1) / q ^ 2) :=
      (((hasDerivAt_const q H).sub ((iq.pow 2).mul_const (p ^ 2))).div iq hn).deriv
    have cp : deriv (fun y : ℂ => (H - q ^ 2 * y ^ 2) / q) p =
        (0 - q ^ 2 * (2 * p ^ (2 - 1 : ℕ) * 1)) / q :=
      (((hasDerivAt_const p H).sub ((ip.pow 2).const_mul (q ^ 2))).div_const q).deriv
    simp only [poissonBracket, aq, ap, bq, bp, cq, cp]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hn] <;> ring
  · intro a b c
    simp only [matMul, sl2, matSmul, matDet, matOne, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro α q p t hn hq hp
    dsimp only
    have iq := hasDerivAt_id' (q t)
    have ip := hasDerivAt_id' (p t)
    have Qq : deriv (fun _ : ℂ => -p t / α) (q t) = 0 := deriv_const (q t) (-p t / α)
    have Qp : deriv (fun y : ℂ => -y / α) (p t) = -1 / α :=
      (ip.neg.div_const α).deriv
    have Pq : deriv (fun x : ℂ => p t ^ 2 + α * x) (q t) = α := by
      convert ((hasDerivAt_const (q t) (p t ^ 2)).add (iq.const_mul α)).deriv using 1 <;> (first | rfl | ring)
    have Pp : deriv (fun y : ℂ => y ^ 2 + α * q t) (p t) = 2 * p t := by
      convert ((ip.pow 2).add (hasDerivAt_const (p t) (α * q t))).deriv using 1 <;> (first | rfl | norm_num)
    have Qt : deriv (fun s => -p s / α) t = -deriv p t / α :=
      (hp.hasDerivAt.neg.div_const α).deriv
    have Pt : deriv (fun s => p s ^ 2 + α * q s) t =
        2 * p t * deriv p t + α * deriv q t := by
      convert ((hp.hasDerivAt.pow 2).add (hq.hasDerivAt.const_mul α)).deriv using 1 <;> (first | rfl | norm_num)
    simp only [poissonBracket, matDet, sl2, Qq, Qp, Pq, Pp, Qt, Pt]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hn] <;> ring
    · ring
    · constructor
      · rintro ⟨h₁, h₂⟩
        rw [h₁, h₂]
        constructor <;> field_simp [hn] <;> ring
      · rintro ⟨h₁, h₂⟩
        have hp' : deriv p t = -α := by
          field_simp [hn] at h₁
          linear_combination -h₁
        rw [hp'] at h₂
        refine ⟨?_, hp'⟩
        apply mul_left_cancel₀ hn
        linear_combination h₂
