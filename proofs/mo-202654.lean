import OMAStatements.S_mo_202654
import Mathlib

-- Problem: mo-202654
-- Upstream: https://mathoverflow.net/questions/202654
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_202654
open OMA.S_mo_202654

variable {K H : Type} {R : CommRingData K} (M : ModData R H)

lemma mapZ (u : H → H) (hu : ∀ x y, u (M.add x y) = M.add (u x) (u y)) :
    u M.zero = M.zero := by
  have e := hu M.zero M.zero
  rw [M.zero_add] at e
  have h := congrArg (fun x => M.add x (M.neg (u M.zero))) e
  rw [M.add_assoc, M.add_neg, M.add_comm, M.zero_add] at h
  exact h.symm

lemma scalarZ (x : H) : M.smul R.zero x = M.zero := by
  have e := M.add_smul R.zero R.zero x
  rw [R.zero_add] at e
  have h := congrArg (fun y => M.add y (M.neg (M.smul R.zero x))) e
  rw [M.add_assoc, M.add_neg, M.add_comm, M.zero_add] at h
  exact h.symm

lemma sumZ {m : ℕ} (f : Fin m → H) (hf : ∀ i, f i = M.zero) :
    msum M f = M.zero := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [msum, ih _ (fun i => hf i.castSucc), M.zero_add, hf]

lemma mapSum (u : H → H) (hu : ∀ x y, u (M.add x y) = M.add (u x) (u y))
    {m : ℕ} (f : Fin m → H) :
    u (msum M f) = msum M (fun i => u (f i)) := by
  induction m with
  | zero => exact mapZ M u hu
  | succ n ih => rw [msum, hu, ih, msum]

lemma singleSum {m : ℕ} (f : Fin m → H) (i : Fin m)
    (hf : ∀ j, j ≠ i → f j = M.zero) : msum M f = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [msum]
    cases i using Fin.lastCases with
    | last =>
      rw [sumZ M _ (fun j => hf _ (Fin.castSucc_ne_last j)), M.zero_add]
    | cast j =>
      rw [hf _ (Ne.symm (Fin.castSucc_ne_last j)), M.add_comm, M.zero_add]
      exact ih _ j (fun k hk => hf _ (fun e => hk (Fin.castSucc_injective _ e)))

abbrev data (L : Type) [CommRing L] : CommRingData L :=
  ⟨0, 1, (· + ·), (· * ·), Neg.neg, add_assoc, zero_add, add_comm, add_neg_cancel,
    mul_assoc, one_mul, mul_comm, mul_add⟩

lemma swap (L : Type) [CommRing L] (t : L) (ht : t * (1 + 1) = 1)
    (hne : (1 : L) ≠ 0) :
      ∃ (F : FourierData (Γ := Fin 2) (z2Alg (data L)))
        (P : FinitePVM (vec2Mod (data L)) 2)
        (π : AlgRep (z2Alg (data L)) (vec2Mod (data L))),
        (∀ f γ, F.ft f γ = z2FourierVal (data L) f γ) ∧
        (∀ γ v, P.proj γ v = z2Proj (data L) t γ v) ∧
        (∀ f v, π.act f v = z2SwapAct (data L) f v) ∧
        (∀ f v, π.act f v = integratedAction F P f v) ∧
        -- Exact Arveson spectra of symmetric, antisymmetric, and mixed vectors
        (∀ γ, ArvesonSpec F π ((data L).one, (data L).one) γ ↔ γ = ⟨0, by omega⟩) ∧
        (∀ γ, ArvesonSpec F π ((data L).one, (data L).neg (data L).one) γ ↔ γ = ⟨1, by omega⟩) ∧
        (∀ γ, ArvesonSpec F π ((data L).one, (data L).zero) γ) := by
  let F : FourierData (Γ := Fin 2) (z2Alg (data L)) := {
    ft := z2FourierVal (data L)
    ft_zero := by
      intro i
      fin_cases i <;> simp [z2FourierVal, z2Alg, data]
    ft_add := by
      intro f g i
      fin_cases i <;> simp [z2FourierVal, z2Alg, data] <;> ring
    ft_smul := by
      intro c f i
      fin_cases i <;> simp [z2FourierVal, z2Alg, data] <;> ring
    ft_mul := by
      intro f g i
      fin_cases i <;> simp [z2FourierVal, z2Alg, data] <;> ring
  }
  let P : FinitePVM (vec2Mod (data L)) 2 := {
    proj := z2Proj (data L) t
    proj_add := by
      intro i a b
      fin_cases i <;> apply Prod.ext <;> simp [z2Proj, vec2Mod, data] <;> ring
    proj_smul := by
      intro i c a
      fin_cases i <;> apply Prod.ext <;> simp [z2Proj, vec2Mod, data] <;> ring
    proj_idem := by
      intro i a
      fin_cases i <;> apply Prod.ext <;> simp [z2Proj] <;> grind
    proj_orth := by
      intro i j a hij
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
      all_goals apply Prod.ext <;> simp [z2Proj, vec2Mod, data] <;> ring
    sum_proj := by
      intro a
      apply Prod.ext <;> simp [msum, z2Proj, vec2Mod, data, Fin.last] <;> grind
  }
  let π : AlgRep (z2Alg (data L)) (vec2Mod (data L)) := {
    act := z2SwapAct (data L)
    act_zero := by intros; simp [z2SwapAct, z2Alg, vec2Mod, data]
    act_add_alg := by
      intros; apply Prod.ext <;> simp [z2SwapAct, z2Alg, vec2Mod, data] <;> ring
    act_smul_alg := by
      intros; apply Prod.ext <;> simp [z2SwapAct, z2Alg, vec2Mod, data] <;> ring
    act_mul := by
      intros; apply Prod.ext <;> simp [z2SwapAct, z2Alg, data] <;> ring
    act_add_vec := by
      intros; apply Prod.ext <;> simp [z2SwapAct, vec2Mod, data] <;> ring
    act_smul_vec := by
      intros; apply Prod.ext <;> simp [z2SwapAct, vec2Mod, data] <;> ring
  }
  refine ⟨F, P, π, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro f v
    apply Prod.ext <;>
      simp [π, F, P, integratedAction, msum, Fin.last, vec2Mod, z2Proj, z2SwapAct,
        z2FourierVal, data] <;> grind
  · intro i
    constructor
    · intro h
      fin_cases i
      · rfl
      · have e := h ![t, -t] (by simp [AnnIdeal, π, z2SwapAct, vec2Mod, data])
        simp [F, z2FourierVal] at e
        exact (hne (ht.symm.trans (by simpa [mul_add] using e))).elim
    · rintro rfl f hf
      simpa [F, π, z2FourierVal, data, AnnIdeal, z2SwapAct, vec2Mod] using
        congrArg Prod.fst hf
  · intro i
    constructor
    · intro h
      fin_cases i
      · have e := h (fun _ => t) (by simp [AnnIdeal, π, z2SwapAct, vec2Mod, data])
        simp [F, z2FourierVal] at e
        exact (hne (ht.symm.trans (by simpa [mul_add] using e))).elim
      · rfl
    · rintro rfl f hf
      simpa [F, π, z2FourierVal, data, AnnIdeal, z2SwapAct, vec2Mod] using
        congrArg Prod.fst hf
  · intro i f hf
    simp [AnnIdeal, π, z2SwapAct, vec2Mod, data] at hf
    simp [F, z2FourierVal, hf.1, hf.2]

end OMA.Aux_mo_202654

open OMA.S_mo_202654 OMA.Aux_mo_202654

theorem OMA.solution : type_of% @OMA.S_mo_202654.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K A H Γ R B M F π
    have az (f : A) := mapZ M (π.act f) (π.act_add_vec f)
    have mul (a : H) (f g : A) (h : AnnIdeal π a g) : AnnIdeal π a (B.mul f g) := by
      unfold AnnIdeal at *
      rw [π.act_mul, h, az]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨π.act_zero a, ?_, ?_, mul a⟩
      · intro f g hf hg
        unfold AnnIdeal at *
        rw [π.act_add_alg, hf, hg, M.zero_add]
      · intro c f hf
        unfold AnnIdeal at *
        rw [π.act_smul_alg, hf, mapZ M _ (M.smul_add c)]
    · intro dom a b i hs
      by_cases ha : ArvesonSpec F π a i
      · exact Or.inl ha
      right
      unfold ArvesonSpec at ha
      push Not at ha
      obtain ⟨f, hf, hn⟩ := ha
      intro g hg
      apply Or.resolve_left (dom (F.ft f i) (F.ft g i) _) hn
      rw [← F.ft_mul]
      apply hs
      have h := mul a g f hf
      rw [B.mul_comm] at h
      have k := mul b f g hg
      unfold AnnIdeal at *
      rw [π.act_add_vec, h, k, M.zero_add]
    · intro g a i hs f hf
      apply hs
      unfold AnnIdeal
      rw [← π.act_mul, B.mul_comm]
      exact mul a g f hf
    · intro U V inv comm vz uz a i
      constructor
      · intro h f hf
        apply h
        unfold AnnIdeal at *
        rw [comm, hf, uz]
      · intro h f hf
        apply h
        unfold AnnIdeal at *
        rw [comm] at hf
        simpa only [inv, vz] using congrArg V hf
    · intro E D
      exact ⟨fun h _ ha i hi => h i (ha i hi), fun _ =>
        ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
         fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩⟩
  · intro K A H R B M m F P π hn dom act bump
    have sz (c : K) := mapZ M (M.smul c) (M.smul_add c)
    have pz (i : Fin m) := mapZ M (P.proj i) (P.proj_add i)
    have spec (a : H) (i : Fin m) : ArvesonSpec F π a i ↔ P.proj i a ≠ M.zero := by
      constructor
      · intro h hi
        obtain ⟨e, he, he'⟩ := bump i
        apply hn
        rw [← he]
        apply h
        unfold AnnIdeal
        rw [act]
        apply sumZ
        intro j
        by_cases hj : j = i
        · subst j
          rw [hi, sz]
        · rw [he' j hj, scalarZ]
      · intro hi f hf
        apply (dom _ _ _).resolve_right hi
        unfold AnnIdeal at hf
        rw [act, integratedAction] at hf
        have h := congrArg (P.proj i) hf
        rw [mapSum M _ (P.proj_add i), pz, singleSum M _ i, P.proj_smul, P.proj_idem] at h
        · exact h
        · intro j hj
          rw [P.proj_smul, P.proj_orth i j a (Ne.symm hj), sz]
    refine ⟨spec, ?_⟩
    intro E a
    constructor
    · intro h
      refine Eq.trans ?_ (P.sum_proj a)
      unfold pvmSubset
      apply congrArg (msum M)
      funext i
      split
      · rfl
      · rename_i he
        exact (Classical.byContradiction fun hp => he (h i ((spec a i).mpr hp)) : P.proj i a = M.zero).symm
    · intro h i hi
      by_contra he
      apply (spec a i).mp hi
      rw [← h]
      unfold pvmSubset
      rw [mapSum M _ (P.proj_add i)]
      apply sumZ
      intro j
      split
      · rename_i hj
        exact P.proj_orth i j a (fun e => he (e.symm ▸ hj))
      · exact pz i
  · intro K A H Γ R B M F π P E loc reg a ha i hi
    by_contra he
    obtain ⟨f, hf, hn⟩ := reg i he
    apply hn
    apply hi
    simpa only [AnnIdeal, ha] using loc f a hf
  · intro K R t ht hn _
    let : Add K := ⟨R.add⟩
    let : Mul K := ⟨R.mul⟩
    let : Neg K := ⟨R.neg⟩
    let : Zero K := ⟨R.zero⟩
    let : One K := ⟨R.one⟩
    let : CommRing K := CommRing.ofMinimalAxioms R.add_assoc R.zero_add
      (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm
      R.one_mul R.left_distrib
    exact swap K t ht hn
