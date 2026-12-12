import OMAStatements.S_mo_202654
import Mathlib

namespace OMA.W2655

open OMA.S_mo_202654

theorem add_zero' {K H : Type} {R : CommRingData K} (M : ModData R H) (x : H) :
    M.add x M.zero = x := by rw [M.add_comm, M.zero_add]

theorem self_zero {K H : Type} {R : CommRingData K} (M : ModData R H) {x : H}
    (h : M.add x x = x) : x = M.zero := by
  calc x = M.add x M.zero := (add_zero' M x).symm
    _ = M.add x (M.add x (M.neg x)) := by rw [M.add_neg]
    _ = M.add (M.add x x) (M.neg x) := by rw [M.add_assoc]
    _ = M.add x (M.neg x) := by rw [h]
    _ = M.zero := M.add_neg x

theorem smul_zero' {K H : Type} {R : CommRingData K} (M : ModData R H) (c : K) :
    M.smul c M.zero = M.zero :=
  self_zero M (by rw [← M.smul_add, M.zero_add])

theorem zero_smul' {K H : Type} {R : CommRingData K} (M : ModData R H) (x : H) :
    M.smul R.zero x = M.zero :=
  self_zero M (by rw [← M.add_smul, R.zero_add])

theorem map_zero' {K H : Type} {R : CommRingData K} (M : ModData R H) (g : H → H)
    (hg : ∀ a b, g (M.add a b) = M.add (g a) (g b)) : g M.zero = M.zero :=
  self_zero M (by rw [← hg, M.zero_add])

theorem map_msum {K H : Type} {R : CommRingData K} (M : ModData R H) (g : H → H)
    (hg : ∀ a b, g (M.add a b) = M.add (g a) (g b)) :
    ∀ (m : Nat) (f : Fin m → H), g (msum M f) = msum M (fun i => g (f i)) := by
  intro m
  induction m with
  | zero => intro f; exact map_zero' M g hg
  | succ n ih =>
    intro f
    show g (M.add (msum M (fun i => f i.castSucc)) (f (Fin.last _))) =
      M.add (msum M (fun i => g (f i.castSucc))) (g (f (Fin.last _)))
    rw [hg, ih]

theorem msum_zero {K H : Type} {R : CommRingData K} (M : ModData R H) :
    ∀ (m : Nat) (f : Fin m → H), (∀ i, f i = M.zero) → msum M f = M.zero := by
  intro m
  induction m with
  | zero => intro f _; rfl
  | succ n ih =>
    intro f hf
    show M.add (msum M (fun i => f i.castSucc)) (f (Fin.last _)) = M.zero
    rw [ih _ (fun i => hf _), hf, M.zero_add]

theorem msum_single {K H : Type} {R : CommRingData K} (M : ModData R H) :
    ∀ (m : Nat) (f : Fin m → H) (j : Fin m), (∀ i, i ≠ j → f i = M.zero) → msum M f = f j := by
  intro m
  induction m with
  | zero => intro f j; exact j.elim0
  | succ n ih =>
    intro f j hf
    show M.add (msum M (fun i => f i.castSucc)) (f (Fin.last _)) = f j
    induction j using Fin.lastCases with
    | last =>
      rw [msum_zero M _ _ (fun i => hf _ (Fin.castSucc_lt_last i).ne), M.zero_add]
    | cast j =>
      rw [ih (fun i => f i.castSucc) j (fun i hi => hf _ (fun h => hi (Fin.castSucc_injective _ h))),
        hf _ (Fin.castSucc_lt_last j).ne', add_zero']

theorem act_vec_zero {K A H : Type} {R : CommRingData K} {Alg : CommAlgData R A}
    {ModH : ModData R H} (π : AlgRep Alg ModH) (f : A) : π.act f ModH.zero = ModH.zero :=
  map_zero' ModH (π.act f) (π.act_add_vec f)

theorem part1 : ∀ (K A H Γ : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
      (F : FourierData (Γ := Γ) Alg) (π : AlgRep Alg ModH),
      (∀ a, AnnIdeal π a Alg.mod.zero ∧
        (∀ f g, AnnIdeal π a f → AnnIdeal π a g → AnnIdeal π a (Alg.mod.add f g)) ∧
        (∀ c f, AnnIdeal π a f → AnnIdeal π a (Alg.mod.smul c f)) ∧
        (∀ f g, AnnIdeal π a g → AnnIdeal π a (Alg.mul f g))) ∧
      ((∀ x y : K, R.mul x y = R.zero → x = R.zero ∨ y = R.zero) →
        ∀ a b γ, ArvesonSpec F π (ModH.add a b) γ →
          ArvesonSpec F π a γ ∨ ArvesonSpec F π b γ) ∧
      (∀ h a γ, ArvesonSpec F π (π.act h a) γ → ArvesonSpec F π a γ) ∧
      (∀ (U Uinv : H → H),
        (∀ a, Uinv (U a) = a) →
        (∀ f a, π.act f (U a) = U (π.act f a)) →
        Uinv ModH.zero = ModH.zero →
        U ModH.zero = ModH.zero →
        ∀ a γ, ArvesonSpec F π (U a) γ ↔ ArvesonSpec F π a γ) ∧
      (∀ (E₁ E₂ : Γ → Prop),
        ((∀ γ, E₁ γ → E₂ γ) → ∀ a, ArvesonSubspace F π E₁ a → ArvesonSubspace F π E₂ a) ∧
        (∀ a, ArvesonSubspace F π (fun γ => E₁ γ ∧ E₂ γ) a ↔
          ArvesonSubspace F π E₁ a ∧ ArvesonSubspace F π E₂ a)) := by
  intro K A H Γ R Alg ModH F π
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨π.act_zero a, ?_, ?_, ?_⟩
    · intro f g hf hg
      unfold AnnIdeal at *
      rw [π.act_add_alg, hf, hg, ModH.zero_add]
    · intro c f hf
      unfold AnnIdeal at *
      rw [π.act_smul_alg, hf, smul_zero']
    · intro f g hg
      unfold AnnIdeal at *
      rw [π.act_mul, hg, act_vec_zero]
  · intro hdom a b γ hsp
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨ha, hb⟩ := hcon
    unfold ArvesonSpec at ha hb
    rw [not_forall] at ha hb
    obtain ⟨f, hf⟩ := ha
    obtain ⟨g, hg⟩ := hb
    rw [Classical.not_imp] at hf hg
    obtain ⟨hf, hfγ⟩ := hf
    obtain ⟨hg, hgγ⟩ := hg
    unfold AnnIdeal at hf hg
    have h1 : AnnIdeal π (ModH.add a b) (Alg.mul f g) := by
      unfold AnnIdeal
      rw [π.act_mul, π.act_add_vec g, hg, add_zero', ← π.act_mul, Alg.mul_comm, π.act_mul, hf,
        act_vec_zero]
    have h2 := hsp _ h1
    rw [F.ft_mul] at h2
    rcases hdom _ _ h2 with h3 | h3
    · exact hfγ h3
    · exact hgγ h3
  · intro h a γ hsp f hf
    apply hsp
    unfold AnnIdeal at *
    rw [← π.act_mul, Alg.mul_comm, π.act_mul, hf, act_vec_zero]
  · intro U Uinv hinv hcomm hUi0 hU0 a γ
    constructor
    · intro hsp f hf
      apply hsp
      unfold AnnIdeal at *
      rw [hcomm, hf, hU0]
    · intro hsp f hf
      apply hsp
      unfold AnnIdeal at *
      rw [hcomm] at hf
      rw [← hinv (π.act f a), hf, hUi0]
  · intro E₁ E₂
    exact ⟨fun h a ha γ hγ => h γ (ha γ hγ),
      fun a => ⟨fun h => ⟨fun γ hγ => (h γ hγ).1, fun γ hγ => (h γ hγ).2⟩,
        fun h γ hγ => ⟨h.1 γ hγ, h.2 γ hγ⟩⟩⟩

theorem part2 : ∀ (K A H : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
      (m : Nat) (F : FourierData (Γ := Fin m) Alg) (P : FinitePVM ModH m)
      (π : AlgRep Alg ModH),
      R.one ≠ R.zero →
      (∀ (c : K) (x : H), ModH.smul c x = ModH.zero → c = R.zero ∨ x = ModH.zero) →
      (∀ f a, π.act f a = integratedAction F P f a) →
      (∀ γ : Fin m, ∃ e : A, F.ft e γ = R.one ∧ ∀ γ' : Fin m, γ' ≠ γ → F.ft e γ' = R.zero) →
      (∀ a γ, ArvesonSpec F π a γ ↔ P.proj γ a ≠ ModH.zero) ∧
      (∀ (E : Fin m → Bool) (a : H),
        ArvesonSubspace F π (fun γ => E γ = true) a ↔ pvmSubset P E a = a) := by
  intro K A H R Alg ModH m F P π h10 htf hact hbump
  have key : ∀ a γ, ArvesonSpec F π a γ ↔ P.proj γ a ≠ ModH.zero := by
    intro a γ
    constructor
    · intro hsp hP
      obtain ⟨e, he1, he0⟩ := hbump γ
      have hann : AnnIdeal π a e := by
        unfold AnnIdeal
        rw [hact]
        unfold integratedAction
        apply msum_zero
        intro i
        by_cases hi : i = γ
        · rw [hi, hP, smul_zero']
        · rw [he0 i hi, zero_smul']
      have := hsp e hann
      rw [he1] at this
      exact h10 this
    · intro hP f hf
      unfold AnnIdeal at hf
      rw [hact] at hf
      unfold integratedAction at hf
      have h1 := congrArg (P.proj γ) hf
      rw [map_msum ModH (P.proj γ) (P.proj_add γ), map_zero' ModH (P.proj γ) (P.proj_add γ),
        msum_single ModH m _ γ] at h1
      · rw [P.proj_smul, P.proj_idem] at h1
        rcases htf _ _ h1 with h2 | h2
        · exact h2
        · exact absurd h2 hP
      · intro i hi
        rw [P.proj_smul, P.proj_orth γ i a (fun h => hi h.symm), smul_zero']
  refine ⟨key, ?_⟩
  intro E a
  constructor
  · intro hsub
    have h1 : (fun i => if E i then P.proj i a else ModH.zero) = fun i => P.proj i a := by
      funext i
      by_cases hE : E i = true
      · rw [if_pos hE]
      · rw [if_neg hE]
        by_contra hne
        exact hE (hsub i ((key a i).mpr (fun h => hne h.symm)))
    unfold pvmSubset
    rw [h1]
    exact P.sum_proj a
  · intro hpv γ hγ
    rw [key] at hγ
    by_contra hE
    apply hγ
    rw [← hpv]
    unfold pvmSubset
    rw [map_msum ModH (P.proj γ) (P.proj_add γ)]
    apply msum_zero
    intro i
    by_cases hi : E i = true
    · rw [if_pos hi]
      apply P.proj_orth
      intro h
      rw [h] at hE
      exact hE hi
    · rw [if_neg hi]
      exact map_zero' ModH (P.proj γ) (P.proj_add γ)

theorem part3 : ∀ (K A H Γ : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
      (F : FourierData (Γ := Γ) Alg) (π : AlgRep Alg ModH)
      (P : (Γ → Prop) → H → H) (E : Γ → Prop),
      (∀ f a, (∀ γ, E γ → F.ft f γ = R.zero) → π.act f (P E a) = ModH.zero) →
      (∀ γ, ¬ E γ → ∃ f : A, (∀ γ', E γ' → F.ft f γ' = R.zero) ∧ F.ft f γ ≠ R.zero) →
      ∀ a, P E a = a → ArvesonSubspace F π E a := by
  intro K A H Γ R Alg ModH F π P E hloc hreg a ha γ hγ
  by_contra hE
  obtain ⟨f, hf0, hfne⟩ := hreg γ hE
  apply hfne
  apply hγ
  unfold AnnIdeal
  rw [← ha]
  exact hloc f a hf0

abbrev toCR {K : Type} (R : CommRingData K) : CommRing K :=
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.left_distrib

theorem part4 : ∀ (K : Type) (R : CommRingData K) (half : K),
      R.mul half (R.add R.one R.one) = R.one →
      R.one ≠ R.zero →
      (∀ x y : K, R.mul x y = R.zero → x = R.zero ∨ y = R.zero) →
      ∃ (F : FourierData (Γ := Fin 2) (z2Alg R))
        (P : FinitePVM (vec2Mod R) 2)
        (π : AlgRep (z2Alg R) (vec2Mod R)),
        (∀ f γ, F.ft f γ = z2FourierVal R f γ) ∧
        (∀ γ v, P.proj γ v = z2Proj R half γ v) ∧
        (∀ f v, π.act f v = z2SwapAct R f v) ∧
        (∀ f v, π.act f v = integratedAction F P f v) ∧
        (∀ γ, ArvesonSpec F π (R.one, R.one) γ ↔ γ = ⟨0, by omega⟩) ∧
        (∀ γ, ArvesonSpec F π (R.one, R.neg R.one) γ ↔ γ = ⟨1, by omega⟩) ∧
        (∀ γ, ArvesonSpec F π (R.one, R.zero) γ) := by
  intro K R half hh h10 hdom
  letI : CommRing K := toCR R
  have hadd : ∀ a b, R.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b, R.mul a b = a * b := fun _ _ => rfl
  have hneg : ∀ a, R.neg a = -a := fun _ => rfl
  have hzero : R.zero = 0 := rfl
  have hone : R.one = 1 := rfl
  simp only [hadd, hmul, hneg, hzero, hone] at hh h10 hdom
  have h2 : half * 2 = 1 := by rw [← hh]; ring
  have h2ne : (1 : K) + 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hh
    exact h10 hh.symm
  let F : FourierData (Γ := Fin 2) (z2Alg R) :=
    { ft := z2FourierVal R
      ft_zero := by
        intro γ
        fin_cases γ <;> simp [z2FourierVal, z2Alg] <;> simp only [hadd, hmul, hneg, hzero, hone] <;> (first | ring1 | (constructor <;> ring1))
      ft_add := by
        intro f g γ
        fin_cases γ <;> simp [z2FourierVal, z2Alg] <;> simp only [hadd, hmul, hneg, hzero, hone] <;> (first | ring1 | (constructor <;> ring1))
      ft_smul := by
        intro c f γ
        fin_cases γ <;> simp [z2FourierVal, z2Alg] <;> simp only [hadd, hmul, hneg, hzero, hone] <;> (first | ring1 | (constructor <;> ring1))
      ft_mul := by
        intro f g γ
        fin_cases γ <;> simp [z2FourierVal, z2Alg] <;> simp only [hadd, hmul, hneg, hzero, hone] <;> (first | ring1 | (constructor <;> ring1)) }
  let P : FinitePVM (vec2Mod R) 2 :=
    { proj := z2Proj R half
      proj_add := by
        intro i a b
        fin_cases i <;> simp [z2Proj, vec2Mod] <;> simp only [hadd, hmul, hneg, hzero, hone] <;>
          (first | ring1 | (constructor <;> ring1))
      proj_smul := by
        intro i c a
        fin_cases i <;> simp [z2Proj, vec2Mod] <;> simp only [hadd, hmul, hneg, hzero, hone] <;>
          (first | ring1 | (constructor <;> ring1))
      proj_idem := by
        intro i a
        fin_cases i <;> simp [z2Proj] <;> simp only [hadd, hmul, hneg, hzero, hone] <;>
          first | linear_combination (half * (a.1 + a.2)) * h2 | (constructor <;> first | linear_combination (half * (a.1 - a.2)) * h2 | linear_combination (half * (a.2 - a.1)) * h2)
      proj_orth := by
        intro i j a hij
        fin_cases i <;> fin_cases j <;> simp at hij <;> simp [z2Proj, vec2Mod] <;>
          simp only [hadd, hmul, hneg, hzero, hone] <;> (first | ring1 | (constructor <;> ring1))
      sum_proj := by
        intro a
        simp [msum, z2Proj, vec2Mod]
        simp only [hadd, hmul, hneg, hzero, hone]
        apply Prod.ext
        · show _ = a.1
          linear_combination a.1 * h2
        · show _ = a.2
          linear_combination a.2 * h2 }
  let π : AlgRep (z2Alg R) (vec2Mod R) :=
    { act := z2SwapAct R
      act_zero := by
        intro a
        simp [z2SwapAct, z2Alg, vec2Mod]
        simp only [hadd, hmul, hneg, hzero, hone]
        (first | ring1 | (constructor <;> ring1))
      act_add_alg := by
        intro f g a
        simp [z2SwapAct, z2Alg, vec2Mod]
        simp only [hadd, hmul, hneg, hzero, hone]
        (first | ring1 | (constructor <;> ring1))
      act_smul_alg := by
        intro c f a
        simp [z2SwapAct, z2Alg, vec2Mod]
        simp only [hadd, hmul, hneg, hzero, hone]
        (first | ring1 | (constructor <;> ring1))
      act_mul := by
        intro f g a
        simp [z2SwapAct, z2Alg]
        simp only [hadd, hmul, hneg, hzero, hone]
        (first | ring1 | (constructor <;> ring1))
      act_add_vec := by
        intro f a b
        simp [z2SwapAct, vec2Mod]
        simp only [hadd, hmul, hneg, hzero, hone]
        (first | ring1 | (constructor <;> ring1))
      act_smul_vec := by
        intro f c a
        simp [z2SwapAct, vec2Mod]
        simp only [hadd, hmul, hneg, hzero, hone]
        first | ring1 | (constructor <;> ring1) }
  refine ⟨F, P, π, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro f v
    show z2SwapAct R f v = msum (vec2Mod R) (fun γ => (vec2Mod R).smul (z2FourierVal R f γ) (z2Proj R half γ v))
    simp [msum, z2Proj, vec2Mod, z2SwapAct, z2FourierVal]
    simp only [hadd, hmul, hneg, hzero, hone]
    constructor
    · linear_combination (-(f 0 * v.1 + f 1 * v.2)) * h2
    · linear_combination (-(f 0 * v.2 + f 1 * v.1)) * h2
  · intro γ
    fin_cases γ
    · refine ⟨fun _ => rfl, fun _ f hf => ?_⟩
      have h1 : z2SwapAct R f (R.one, R.one) = (R.zero, R.zero) := hf
      simp only [z2SwapAct, Prod.mk.injEq, hadd, hmul, hneg, hzero, hone, Fin.zero_eta, Fin.mk_one] at h1
      show z2FourierVal R f ⟨0, by omega⟩ = R.zero
      simp [z2FourierVal]
      simp only [hadd, hmul, hneg, hzero, hone]
      linear_combination h1.1
    · refine ⟨fun hsp => ?_, fun h => absurd h (by decide)⟩
      exfalso
      have hann : z2SwapAct R (fun x => if x.val = 0 then R.one else R.neg R.one) (R.one, R.one)
          = (R.zero, R.zero) := by
        simp [z2SwapAct]
        simp only [hadd, hmul, hneg, hzero, hone]
        first | ring1 | (constructor <;> ring1)
      have h3 : z2FourierVal R (fun x => if x.val = 0 then R.one else R.neg R.one) ⟨1, by omega⟩
          = R.zero := hsp (fun x => if x.val = 0 then R.one else R.neg R.one) hann
      simp [z2FourierVal] at h3
      simp only [hadd, hmul, hneg, hzero, hone] at h3
      apply h2ne
      linear_combination h3
  · intro γ
    fin_cases γ
    · refine ⟨fun hsp => ?_, fun h => absurd h (by decide)⟩
      exfalso
      have hann : z2SwapAct R (fun _ => R.one) (R.one, R.neg R.one) = (R.zero, R.zero) := by
        simp [z2SwapAct]
        simp only [hadd, hmul, hneg, hzero, hone]
        first | ring1 | (constructor <;> ring1)
      have h3 : z2FourierVal R (fun _ => R.one) ⟨0, by omega⟩ = R.zero := hsp (fun _ => R.one) hann
      simp [z2FourierVal] at h3
      simp only [hadd, hmul, hneg, hzero, hone] at h3
      apply h2ne
      linear_combination h3
    · refine ⟨fun _ => rfl, fun _ f hf => ?_⟩
      have h1 : z2SwapAct R f (R.one, R.neg R.one) = (R.zero, R.zero) := hf
      simp only [z2SwapAct, Prod.mk.injEq, hadd, hmul, hneg, hzero, hone, Fin.zero_eta, Fin.mk_one] at h1
      show z2FourierVal R f ⟨1, by omega⟩ = R.zero
      simp [z2FourierVal]
      simp only [hadd, hmul, hneg, hzero, hone]
      linear_combination h1.1
  · intro γ f hf
    have h1 : z2SwapAct R f (R.one, R.zero) = (R.zero, R.zero) := hf
    simp only [z2SwapAct, Prod.mk.injEq, hadd, hmul, hneg, hzero, hone, Fin.zero_eta, Fin.mk_one] at h1
    show z2FourierVal R f γ = R.zero
    fin_cases γ
    · simp [z2FourierVal]
      simp only [hadd, hmul, hneg, hzero, hone]
      linear_combination h1.1 + h1.2
    · simp [z2FourierVal]
      simp only [hadd, hmul, hneg, hzero, hone]
      linear_combination h1.1 - h1.2

end OMA.W2655

theorem OMA.solution : type_of% @OMA.S_mo_202654.main :=
  ⟨OMA.W2655.part1, OMA.W2655.part2, OMA.W2655.part3, OMA.W2655.part4⟩
