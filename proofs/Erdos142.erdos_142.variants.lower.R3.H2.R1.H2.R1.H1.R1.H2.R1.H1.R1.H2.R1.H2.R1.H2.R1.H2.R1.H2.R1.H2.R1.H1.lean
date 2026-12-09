import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Dense and low-mean cases for a scored positive-rank interval patch. The prime-block argument and underlying progression mathematics are due to OpenAI. Thomas Fredrickson with Codex supplied the port and registry specialization. -/
-- The prime-block lemma R1Mean.prime_block is cited from the imported ancestor reduction
-- Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1, which carries
-- the same lemma with the same statement.
open Real MvPolynomial Set
open scoped NNReal BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k hk patch ok result E hE x a b D hx ha hab hb absolute N f hN hf elevated
  obtain ⟨y,M,u,q,hy,hq,hinside,hM,hmean⟩ := elevated
  let U := (2+x)^E
  let F (n : ℕ) := f (u+q*n)
  have hsize : exp ((2+y)^2) ≤ (M:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hN (exp_pos ((2+y)^2-U)).le
    change exp ((2+y)^2-U)*exp U ≤ _ at h
    rw [← exp_add,sub_add_cancel] at h
    exact h.trans hM
  obtain ⟨P,m,hP,hbig,hblock,hlen,hm⟩ := R1Mean.prime_block y a M F
    (hx.trans hy) ((exp_pos _).le.trans ha) hsize (fun i hi => (hf.1 _ (hinside i hi)).2) hmean
  let B (n : ℕ) := F (m*P+n)
  have block (i : ℕ) (hi : i<P) : m*P+i<M := by
    rw [Nat.add_mul,Nat.one_mul] at hblock; omega
  have hB : ok P B := by
    refine ⟨fun i hi => hf.1 _ (hinside _ (block i hi)),?_⟩
    rintro ⟨s,v,hv,gap⟩
    apply hf.2
    refine ⟨u+q*(m*P+s),q*v,Nat.mul_pos hq hv,fun j hj => ?_⟩
    rw [show u+q*(m*P+s)+j*(q*v)=u+q*(m*P+(s+j*v)) by ring]
    exact ⟨hinside _ (block _ (gap j hj).1),(gap j hj).2⟩
  obtain ⟨d,J,s,v,H,hH,hd,hv,hin,hJ,hval⟩ := absolute P B hP
    ((exp_le_exp.mpr hy).trans hbig) hB hm
  obtain ⟨w,T,φ,L,hmono,hwi,hT,hφ,hsup,hLip,hL,hrepr⟩ := hH
  have xU : x ≤ U := by
    have h := pow_le_pow_right₀ (show 1≤2+x by linarith) (show 1≤E by omega)
    exact (by linarith : x≤2+x).trans (by simpa [U] using h)
  refine ⟨d,J,u+q*(m*P+s),q*v,H,
    ⟨w,T,φ,L,hmono,hwi,hT,hφ,hsup,hLip,hL.trans (exp_le_exp.mpr (sub_le_sub_right xU _)),hrepr⟩,
    hd,Nat.mul_pos hq hv,?_,?_,?_⟩
  · intro j hj; rw [show u+q*(m*P+s)+q*v*j=u+q*(m*P+(s+v*j)) by ring]
    exact hinside _ (block _ (hin j hj))
  · have h := mul_le_mul_of_nonneg_left hM (exp_pos (-((2+y)^2))).le
    rw [← mul_assoc,← exp_add,show -(2+y)^2+((2+y)^2-(2+x)^E) = -U by dsimp [U]; ring] at h
    exact h.trans (hlen.trans ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hy))
      (Nat.cast_nonneg P)).trans hJ))
  · apply ((exp_le_exp.mpr (neg_le_neg xU)).trans hval).trans_eq
    apply Finset.expect_congr rfl
    intro j _
    dsimp only [B,F]
    rw [show u+q*(m*P+(s+v*j.val))=u+q*(m*P+s)+q*v*j.val by ring]
