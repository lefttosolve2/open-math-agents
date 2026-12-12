import OMAStatements.S_mo_202654
import Mathlib

/-!
Parts 1 and 3 are direct manipulations of the annihilator ideals (using commutativity of the
algebra and the additivity of the action). Part 2 builds local Mathlib instances (`CommRing K`,
`AddCommGroup H`, `Module K H`) from the raw data, rewrites the custom finite sums `msum` as
`Finset` sums, and applies a spectral projection to the integrated action. Part 4 constructs the
explicit `ℤ/2ℤ` data (all identities are entrywise ring identities using `half * 2 = 1`) and reads
off the spectra from Part 2.
-/

open OMA.S_mo_202654 in
theorem OMA.solution : type_of% @OMA.S_mo_202654.main := by
  have P2 : ∀ (K A H : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
      (m : Nat) (F : FourierData (Γ := Fin m) Alg) (P : FinitePVM ModH m)
      (π : AlgRep Alg ModH),
      R.one ≠ R.zero →
      (∀ (c : K) (x : H), ModH.smul c x = ModH.zero → c = R.zero ∨ x = ModH.zero) →
      (∀ f a, π.act f a = integratedAction F P f a) →
      (∀ γ : Fin m, ∃ e : A, F.ft e γ = R.one ∧ ∀ γ' : Fin m, γ' ≠ γ → F.ft e γ' = R.zero) →
      (∀ a γ, ArvesonSpec F π a γ ↔ P.proj γ a ≠ ModH.zero) ∧
      (∀ (E : Fin m → Bool) (a : H),
        ArvesonSubspace F π (fun γ => E γ = true) a ↔ pvmSubset P E a = a) := by
    intro K A H R Alg ModH m F P π h10 htors hint hbump
    let _ : CommRing K := @CommRing.ofMinimalAxioms K ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    let _ : AddCommGroup H :=
      { @AddGroup.ofLeftAxioms H ⟨ModH.add⟩ ⟨ModH.neg⟩ ⟨ModH.zero⟩ ModH.add_assoc ModH.zero_add
          (fun a => (ModH.add_comm (ModH.neg a) a).trans (ModH.add_neg a)) with
        add_comm := ModH.add_comm }
    let _ : Module K H := @Module.ofMinimalAxioms K H _ _ ⟨ModH.smul⟩ ModH.smul_add ModH.add_smul
      ModH.smul_mul ModH.smul_one
    have hmsum : ∀ (n : ℕ) (g : Fin n → H), msum ModH g = ∑ i, g i := by
      intro n
      induction n with
      | zero => intro g; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
      | succ n ih => intro g; rw [Fin.sum_univ_castSucc, ← ih (fun i => g i.castSucc)]; rfl
    have hPsum : ∀ (γ : Fin m) (s : Finset (Fin m)) (g : Fin m → H),
        P.proj γ (∑ i ∈ s, g i) = ∑ i ∈ s, P.proj γ (g i) :=
      fun γ s g => map_sum (AddMonoidHom.mk' (P.proj γ) (P.proj_add γ)) g s
    have hP0 : ∀ γ : Fin m, P.proj γ 0 = 0 :=
      fun γ => map_zero (AddMonoidHom.mk' (P.proj γ) (P.proj_add γ))
    have hPs : ∀ (i : Fin m) (c : K) (x : H), P.proj i (c • x) = c • P.proj i x := P.proj_smul
    have hPo : ∀ (i j : Fin m) (x : H), i ≠ j → P.proj i (P.proj j x) = 0 := P.proj_orth
    have htors' : ∀ (c : K) (x : H), c • x = 0 → c = 0 ∨ x = 0 := htors
    have hspec : ∀ a γ, ArvesonSpec F π a γ ↔ P.proj γ a ≠ 0 := by
      intro a γ
      constructor
      · intro hsp hP
        obtain ⟨e, he1, he2⟩ := hbump γ
        have hann : π.act e a = 0 := by
          rw [hint]
          show msum ModH (fun γ' => F.ft e γ' • P.proj γ' a) = 0
          rw [hmsum]
          apply Finset.sum_eq_zero
          intro γ' _
          by_cases hγ : γ' = γ
          · rw [hγ, hP, smul_zero]
          · rw [he2 γ' hγ]
            exact zero_smul K _
        exact h10 (he1.symm.trans (hsp e hann))
      · intro hP f hf
        have hf' : π.act f a = 0 := hf
        rw [hint] at hf'
        have h3 := (congrArg (P.proj γ) hf').trans (hP0 γ)
        rw [show integratedAction F P f a = ∑ γ', F.ft f γ' • P.proj γ' a from hmsum _ _] at h3
        have h4 : ∑ γ', P.proj γ (F.ft f γ' • P.proj γ' a) = P.proj γ (F.ft f γ • P.proj γ a) := by
          apply Finset.sum_eq_single γ
          · intro b _ hb
            rw [hPs, hPo γ b a (Ne.symm hb), smul_zero]
          · intro h
            exact absurd (Finset.mem_univ γ) h
        rw [hPsum, h4, hPs, P.proj_idem] at h3
        rcases htors' _ _ h3 with h5 | h5
        · exact h5
        · exact absurd h5 hP
    refine ⟨fun a γ => hspec a γ, ?_⟩
    intro E a
    have hsub : pvmSubset P E a = ∑ i, (if E i = true then P.proj i a else 0) := hmsum _ _
    have hsum : ∑ i, P.proj i a = a := by
      rw [← hmsum]
      exact P.sum_proj a
    constructor
    · intro h
      rw [hsub]
      calc ∑ i, (if E i = true then P.proj i a else 0) = ∑ i, P.proj i a := by
            apply Finset.sum_congr rfl
            intro i _
            split_ifs with hi
            · rfl
            · by_contra hne
              exact hi (h i ((hspec a i).2 (fun h0 => hne h0.symm)))
        _ = a := hsum
    · intro h γ hγ
      show E γ = true
      by_contra hE
      apply (hspec a γ).1 hγ
      rw [← h, hsub, hPsum]
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · exact hPo γ i a (fun hγi => hE (by rw [hγi]; exact hi))
      · exact hP0 γ
  refine ⟨?_, P2, ?_, ?_⟩
  · intro K A H Γ R Alg ModH F π
    let _ : AddGroup H := @AddGroup.ofLeftAxioms H ⟨ModH.add⟩ ⟨ModH.neg⟩ ⟨ModH.zero⟩
      ModH.add_assoc ModH.zero_add (fun a => (ModH.add_comm (ModH.neg a) a).trans (ModH.add_neg a))
    have hact0 : ∀ f, π.act f ModH.zero = ModH.zero :=
      fun f => map_zero (AddMonoidHom.mk' (π.act f) (π.act_add_vec f))
    have hsm0 : ∀ c, ModH.smul c ModH.zero = ModH.zero :=
      fun c => map_zero (AddMonoidHom.mk' (ModH.smul c) (ModH.smul_add c))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨π.act_zero a, ?_, ?_, ?_⟩
      · intro f g hf hg
        have hf' : π.act f a = ModH.zero := hf
        have hg' : π.act g a = ModH.zero := hg
        show π.act (Alg.mod.add f g) a = ModH.zero
        rw [π.act_add_alg, hf', hg']
        exact ModH.zero_add _
      · intro c f hf
        have hf' : π.act f a = ModH.zero := hf
        show π.act (Alg.mod.smul c f) a = ModH.zero
        rw [π.act_smul_alg, hf']
        exact hsm0 c
      · intro f g hg
        have hg' : π.act g a = ModH.zero := hg
        show π.act (Alg.mul f g) a = ModH.zero
        rw [π.act_mul, hg']
        exact hact0 f
    · intro hdom a b γ hsp
      by_cases ha : ArvesonSpec F π a γ
      · exact Or.inl ha
      · right
        intro g hg
        by_contra hgγ
        apply ha
        intro f hf
        by_contra hfγ
        have hf' : π.act f a = ModH.zero := hf
        have hg' : π.act g b = ModH.zero := hg
        have e1 : π.act (Alg.mul f g) a = ModH.zero := by
          rw [Alg.mul_comm, π.act_mul, hf', hact0]
        have e2 : π.act (Alg.mul f g) b = ModH.zero := by
          rw [π.act_mul, hg', hact0]
        have hfg : AnnIdeal π (ModH.add a b) (Alg.mul f g) := by
          show π.act (Alg.mul f g) (ModH.add a b) = ModH.zero
          rw [π.act_add_vec, e1, e2]
          exact ModH.zero_add _
        have h1 := hsp _ hfg
        rw [F.ft_mul] at h1
        rcases hdom _ _ h1 with h2 | h2
        · exact hfγ h2
        · exact hgγ h2
    · intro h a γ hsp f hf
      apply hsp f
      have hf' : π.act f a = ModH.zero := hf
      show π.act f (π.act h a) = ModH.zero
      rw [← π.act_mul, Alg.mul_comm, π.act_mul, hf', hact0]
    · intro U Uinv hUinv hcomm hUi0 hU0 a γ
      constructor
      · intro hsp f hf
        apply hsp f
        have hf' : π.act f a = ModH.zero := hf
        show π.act f (U a) = ModH.zero
        rw [hcomm, hf', hU0]
      · intro hsp f hf
        apply hsp f
        have hf' : π.act f (U a) = ModH.zero := hf
        show π.act f a = ModH.zero
        rw [hcomm] at hf'
        rw [← hUinv (π.act f a), hf', hUi0]
    · intro E₁ E₂
      refine ⟨fun hE a ha γ hγ => hE γ (ha γ hγ), fun a => ⟨fun h => ⟨fun γ hγ => (h γ hγ).1,
        fun γ hγ => (h γ hγ).2⟩, fun h γ hγ => ⟨h.1 γ hγ, h.2 γ hγ⟩⟩⟩
  · intro K A H Γ R Alg ModH F π P E hloc hwien a hPa γ hγ
    by_contra hE
    obtain ⟨f, hf0, hfγ⟩ := hwien γ hE
    apply hfγ
    apply hγ f
    have h := hloc f a hf0
    rw [hPa] at h
    exact h
  · intro K R half hh h10 hdom
    let _ : CommRing K := @CommRing.ofMinimalAxioms K ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    have hh' : half * (1 + 1) = 1 := hh
    have hdom' : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0 := hdom
    let F : FourierData (Γ := Fin 2) (z2Alg R) :=
      { ft := z2FourierVal R
        ft_zero := by
          intro γ
          fin_cases γ
          · show (0 : K) + 0 = 0
            ring
          · show (0 : K) + -0 = 0
            ring
        ft_add := by
          intro f g γ
          fin_cases γ
          · show (f 0 + g 0) + (f 1 + g 1) = (f 0 + f 1) + (g 0 + g 1)
            ring
          · show (f 0 + g 0) + -(f 1 + g 1) = (f 0 + -f 1) + (g 0 + -g 1)
            ring
        ft_smul := by
          intro c f γ
          fin_cases γ
          · show c * f 0 + c * f 1 = c * (f 0 + f 1)
            ring
          · show c * f 0 + -(c * f 1) = c * (f 0 + -f 1)
            ring
        ft_mul := by
          intro f g γ
          fin_cases γ
          · show (f 0 * g 0 + f 1 * g 1) + (f 0 * g 1 + f 1 * g 0) = (f 0 + f 1) * (g 0 + g 1)
            ring
          · show (f 0 * g 0 + f 1 * g 1) + -(f 0 * g 1 + f 1 * g 0) = (f 0 + -f 1) * (g 0 + -g 1)
            ring }
    let P : FinitePVM (vec2Mod R) 2 :=
      { proj := z2Proj R half
        proj_add := by
          intro i a b
          fin_cases i
          · exact Prod.ext
              (show half * ((a.1 + b.1) + (a.2 + b.2)) = half * (a.1 + a.2) + half * (b.1 + b.2)
                by ring)
              (show half * ((a.1 + b.1) + (a.2 + b.2)) = half * (a.1 + a.2) + half * (b.1 + b.2)
                by ring)
          · exact Prod.ext
              (show half * ((a.1 + b.1) + -(a.2 + b.2)) =
                half * (a.1 + -a.2) + half * (b.1 + -b.2) by ring)
              (show half * ((a.2 + b.2) + -(a.1 + b.1)) =
                half * (a.2 + -a.1) + half * (b.2 + -b.1) by ring)
        proj_smul := by
          intro i c a
          fin_cases i
          · exact Prod.ext
              (show half * (c * a.1 + c * a.2) = c * (half * (a.1 + a.2)) by ring)
              (show half * (c * a.1 + c * a.2) = c * (half * (a.1 + a.2)) by ring)
          · exact Prod.ext
              (show half * (c * a.1 + -(c * a.2)) = c * (half * (a.1 + -a.2)) by ring)
              (show half * (c * a.2 + -(c * a.1)) = c * (half * (a.2 + -a.1)) by ring)
        proj_idem := by
          intro i a
          fin_cases i
          · exact Prod.ext
              (show half * (half * (a.1 + a.2) + half * (a.1 + a.2)) = half * (a.1 + a.2) by
                linear_combination (half * (a.1 + a.2)) * hh')
              (show half * (half * (a.1 + a.2) + half * (a.1 + a.2)) = half * (a.1 + a.2) by
                linear_combination (half * (a.1 + a.2)) * hh')
          · exact Prod.ext
              (show half * (half * (a.1 + -a.2) + -(half * (a.2 + -a.1))) = half * (a.1 + -a.2) by
                linear_combination (half * (a.1 + -a.2)) * hh')
              (show half * (half * (a.2 + -a.1) + -(half * (a.1 + -a.2))) = half * (a.2 + -a.1) by
                linear_combination (half * (a.2 + -a.1)) * hh')
        proj_orth := by
          intro i j a hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact Prod.ext
              (show half * (half * (a.1 + -a.2) + half * (a.2 + -a.1)) = 0 by ring)
              (show half * (half * (a.1 + -a.2) + half * (a.2 + -a.1)) = 0 by ring)
          · exact Prod.ext
              (show half * (half * (a.1 + a.2) + -(half * (a.1 + a.2))) = 0 by ring)
              (show half * (half * (a.1 + a.2) + -(half * (a.1 + a.2))) = 0 by ring)
          · exact absurd rfl hij
        sum_proj := by
          intro a
          exact Prod.ext
            (show 0 + half * (a.1 + a.2) + half * (a.1 + -a.2) = a.1 by
              linear_combination a.1 * hh')
            (show 0 + half * (a.1 + a.2) + half * (a.2 + -a.1) = a.2 by
              linear_combination a.2 * hh') }
    let π : AlgRep (z2Alg R) (vec2Mod R) :=
      { act := z2SwapAct R
        act_zero := by
          intro a
          exact Prod.ext (show 0 * a.1 + 0 * a.2 = (0 : K) by ring)
            (show 0 * a.2 + 0 * a.1 = (0 : K) by ring)
        act_add_alg := by
          intro f g a
          exact Prod.ext
            (show (f 0 + g 0) * a.1 + (f 1 + g 1) * a.2 =
              (f 0 * a.1 + f 1 * a.2) + (g 0 * a.1 + g 1 * a.2) by ring)
            (show (f 0 + g 0) * a.2 + (f 1 + g 1) * a.1 =
              (f 0 * a.2 + f 1 * a.1) + (g 0 * a.2 + g 1 * a.1) by ring)
        act_smul_alg := by
          intro c f a
          exact Prod.ext
            (show c * f 0 * a.1 + c * f 1 * a.2 = c * (f 0 * a.1 + f 1 * a.2) by ring)
            (show c * f 0 * a.2 + c * f 1 * a.1 = c * (f 0 * a.2 + f 1 * a.1) by ring)
        act_mul := by
          intro f g a
          exact Prod.ext
            (show (f 0 * g 0 + f 1 * g 1) * a.1 + (f 0 * g 1 + f 1 * g 0) * a.2 =
              f 0 * (g 0 * a.1 + g 1 * a.2) + f 1 * (g 0 * a.2 + g 1 * a.1) by ring)
            (show (f 0 * g 0 + f 1 * g 1) * a.2 + (f 0 * g 1 + f 1 * g 0) * a.1 =
              f 0 * (g 0 * a.2 + g 1 * a.1) + f 1 * (g 0 * a.1 + g 1 * a.2) by ring)
        act_add_vec := by
          intro f a b
          exact Prod.ext
            (show f 0 * (a.1 + b.1) + f 1 * (a.2 + b.2) =
              (f 0 * a.1 + f 1 * a.2) + (f 0 * b.1 + f 1 * b.2) by ring)
            (show f 0 * (a.2 + b.2) + f 1 * (a.1 + b.1) =
              (f 0 * a.2 + f 1 * a.1) + (f 0 * b.2 + f 1 * b.1) by ring)
        act_smul_vec := by
          intro f c a
          exact Prod.ext
            (show f 0 * (c * a.1) + f 1 * (c * a.2) = c * (f 0 * a.1 + f 1 * a.2) by ring)
            (show f 0 * (c * a.2) + f 1 * (c * a.1) = c * (f 0 * a.2 + f 1 * a.1) by ring) }
    have hint : ∀ f v, π.act f v = integratedAction F P f v := by
      intro f v
      exact Prod.ext
        (show f 0 * v.1 + f 1 * v.2 =
          0 + (f 0 + f 1) * (half * (v.1 + v.2)) + (f 0 + -f 1) * (half * (v.1 + -v.2)) by
          linear_combination (-(f 0 * v.1 + f 1 * v.2)) * hh')
        (show f 0 * v.2 + f 1 * v.1 =
          0 + (f 0 + f 1) * (half * (v.1 + v.2)) + (f 0 + -f 1) * (half * (v.2 + -v.1)) by
          linear_combination (-(f 0 * v.2 + f 1 * v.1)) * hh')
    have htors : ∀ (c : K) (x : K × K), (vec2Mod R).smul c x = (vec2Mod R).zero →
        c = R.zero ∨ x = (vec2Mod R).zero := by
      intro c x h
      by_cases hc : c = 0
      · exact Or.inl hc
      · right
        have h1 : c * x.1 = 0 := congrArg Prod.fst h
        have h2 : c * x.2 = 0 := congrArg Prod.snd h
        rcases hdom' _ _ h1 with h1 | h1
        · exact absurd h1 hc
        rcases hdom' _ _ h2 with h2 | h2
        · exact absurd h2 hc
        exact Prod.ext h1 h2
    have hbump : ∀ γ : Fin 2, ∃ e : Fin 2 → K, F.ft e γ = R.one ∧
        ∀ γ' : Fin 2, γ' ≠ γ → F.ft e γ' = R.zero := by
      intro γ
      fin_cases γ
      · refine ⟨fun _ => half, ?_, ?_⟩
        · show half + half = 1
          linear_combination hh'
        · intro γ' hγ'
          fin_cases γ'
          · exact absurd rfl hγ'
          · show half + -half = 0
            ring
      · refine ⟨fun i => if i.val = 0 then half else -half, ?_, ?_⟩
        · show half + -(-half) = 1
          linear_combination hh'
        · intro γ' hγ'
          fin_cases γ'
          · show half + -half = 0
            ring
          · exact absurd rfl hγ'
    have key := (P2 K (Fin 2 → K) (K × K) R (z2Alg R) (vec2Mod R) 2 F P π h10 htors hint hbump).1
    refine ⟨F, P, π, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hint, ?_, ?_, ?_⟩
    · intro γ
      rw [key]
      fin_cases γ
      · refine ⟨fun _ => rfl, fun _ h0 => h10 ?_⟩
        exact hh'.symm.trans (congrArg Prod.fst h0)
      · constructor
        · intro h
          exfalso
          apply h
          exact Prod.ext (show half * (1 + -1) = (0 : K) by ring)
            (show half * (1 + -1) = (0 : K) by ring)
        · intro h
          exact absurd h (by decide)
    · intro γ
      rw [key]
      fin_cases γ
      · constructor
        · intro h
          exfalso
          apply h
          exact Prod.ext (show half * (1 + -1) = (0 : K) by ring)
            (show half * (1 + -1) = (0 : K) by ring)
        · intro h
          exact absurd h (by decide)
      · refine ⟨fun _ => rfl, fun _ h0 => h10 ?_⟩
        have h3 : half * (1 + -(-1)) = (0 : K) := congrArg Prod.fst h0
        show (1 : K) = 0
        linear_combination h3 - hh'
    · intro γ
      rw [key]
      fin_cases γ
      · intro h0
        apply h10
        have h3 : half * (1 + 0) = (0 : K) := congrArg Prod.fst h0
        show (1 : K) = 0
        linear_combination 2 * h3 - hh'
      · intro h0
        apply h10
        have h3 : half * (1 + -0) = (0 : K) := congrArg Prod.fst h0
        show (1 : K) = 0
        linear_combination 2 * h3 - hh'
