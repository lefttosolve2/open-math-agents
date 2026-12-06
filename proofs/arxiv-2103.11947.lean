import OMAStatements.S_arxiv_2103_11947

-- Mukeru and Mulaudzi, arXiv:2103.11947 §6.2; Lean statement by @unbowedgod.
-- Lean proof for @my-other-github-account, Apache-2.0.
open OMA.S_arxiv_2103_11947

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  let t : ℝ := 2 * Real.pi * θ
  let z : ℂ := (t : ℂ) * Complex.I
  let a := (q : ℂ) * Complex.exp z
  let b := (q : ℂ) * Complex.exp (-z)
  have ha : ‖a‖ < 1 := by simpa [a,z, norm_mul, Complex.norm_exp_ofReal_mul_I] using hq
  have hb : ‖b‖ < 1 := by simpa [b,z, Complex.exp_neg, norm_mul, Complex.norm_exp_ofReal_mul_I] using hq
  have hp : HasSum (fun n : ℕ => spectralTerm q θ n) (1-a)⁻¹ := by
    convert hasSum_geometric_of_norm_lt_one ha using 1 <;> try rfl
    funext n
    simp [spectralTerm,a,z,t,mul_pow,← Complex.exp_nat_mul,mul_assoc]
  have hm : HasSum (fun n : ℕ => spectralTerm q θ (-(↑n+1))) ((1-b)⁻¹*b) := by
    convert (hasSum_geometric_of_norm_lt_one hb).mul_right b using 1 <;> try rfl
    funext n
    change spectralTerm q θ (Int.negSucc n) = b^n*b
    rw [←pow_succ]; simp [spectralTerm,b,z,t,mul_pow,← Complex.exp_nat_mul]
    congr 2 <;> push_cast <;> ring_nf <;> simp
  rw [(hp.of_nat_of_neg_add_one hm).tsum_eq]
  have hab : a*b = (q:ℂ)^2 := by simp [a,b,Complex.exp_neg, sq, mul_mul_mul_comm, Complex.exp_ne_zero]
  have hs : a+b = 2*(q:ℂ)*(Real.cos t : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]; change _ = 2*(q:ℂ)*((Complex.exp z + Complex.exp (-z))/2)
    dsimp [a,b]; ring
  have had : 1-a ≠ 0 := sub_ne_zero.mpr (fun e => by rw [←e] at ha; simp at ha)
  have hbd : 1-b ≠ 0 := sub_ne_zero.mpr (fun e => by rw [←e] at hb; simp at hb)
  change _ = (1-(q:ℂ)^2)/(1-2*(q:ℂ)*(Real.cos t : ℂ)+(q:ℂ)^2)
  rw [← hab, ← hs, show 1-(a+b)+a*b = (1-a)*(1-b) by ring]
  field_simp <;> ring
