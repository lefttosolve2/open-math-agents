import OMAStatements.S_mo_428094

open Finset OMA.S_mo_428094

theorem OMA.solution : type_of% @OMA.S_mo_428094.main := by
  classical
  intro k _ _ n _ q ζ ξ hq hζ hξ
  have hp (i : ZMod n) : q^i.val = q^(i-1).val*q := by
    have he : (i.val : ZMod n) = ((i-1).val+1 : ℕ) := by
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,sub_add_cancel]
    have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
    have hmod (m : ℕ) : q^(m%n) = q^m := by
      rw [hq.eq_orderOf]
      exact pow_mod_orderOf _ _
    calc
      q^i.val = q^(i.val%n) := (hmod _).symm
      _ = q^(((i-1).val+1)%n) := congrArg (q^·) hh
      _ = q^((i-1).val+1) := hmod _
      _ = _ := pow_succ _ _
  constructor
  · apply LinearMap.ext
    intro v
    funext i
    change ζ*q^i.val*(ξ*v (i-1)) = q*(ξ*(ζ*q^(i-1).val*v (i-1)))
    rw [hp]
    ring
  · intro W hX hY
    by_cases hw : W = ⊥
    · exact Or.inl hw
    right
    have hnot : ¬ ∀ v ∈ W, v = 0 := fun h => hw ((Submodule.eq_bot_iff W).mpr h)
    push_neg at hnot
    obtain ⟨v,hv,hv0⟩ := hnot
    have hv' : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv0 (funext h)
    obtain ⟨i,hi⟩ := hv'
    let a (j : ZMod n) := ζ*q^j.val
    have ha : Function.Injective a := by
      intro j l h
      have he := hq.pow_inj j.val_lt l.val_lt (mul_left_cancel₀ hζ h)
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun m : ℕ => (m : ZMod n)) he
    have hx (s : Finset (ZMod n)) : i ∉ s →
        ∃ w ∈ W, w i ≠ 0 ∧ ∀ j ∈ s, w j = 0 := by
      induction s using Finset.induction_on with
      | empty => exact fun _ => ⟨v,hv,hi,by simp⟩
      | @insert j s hj ih =>
        intro h
        have hji : j ≠ i := fun hji => h (hji ▸ mem_insert_self j s)
        obtain ⟨w,hw,hwi,hws⟩ := ih (fun he => h (mem_insert_of_mem he))
        let u := X q ζ w-a j • w
        have hu : ∀ l, u l = (a l-a j)*w l := by
          intro l
          change a l*w l-a j*w l = _
          ring
        refine ⟨u,W.sub_mem (hX w hw) (W.smul_mem _ hw),?_,?_⟩
        · rw [hu]
          exact mul_ne_zero (sub_ne_zero.mpr (fun e => hji (ha e).symm)) hwi
        · intro l hl
          rw [hu]
          rcases mem_insert.mp hl with rfl | hl
          · simp
          · rw [hws l hl,mul_zero]
    obtain ⟨w,hw,hwi,hws⟩ := hx (univ.erase i) (notMem_erase _ _)
    have hsingle : Pi.single i (1:k) ∈ W := by
      have he : w i • Pi.single i (1:k) = w := by
        funext j
        by_cases hj : j=i
        · subst j
          simp [Pi.smul_apply,smul_eq_mul]
        · rw [Pi.smul_apply,Pi.single_eq_of_ne hj,smul_zero,hws j (mem_erase.mpr ⟨hj,mem_univ _⟩)]
      rw [← he] at hw
      have h := W.smul_mem (w i)⁻¹ hw
      simpa only [smul_smul,inv_mul_cancel₀ hwi,one_smul] using h
    have hshift (j : ZMod n) (hj : Pi.single j (1:k) ∈ W) : Pi.single (j+1) (1:k) ∈ W := by
      have he : Y ξ (Pi.single j (1:k)) = ξ • Pi.single (j+1) (1:k) := by
        funext l
        have hh : l-1=j ↔ l=j+1 := sub_eq_iff_eq_add
        change ξ*((Pi.single j (1:k) : ZMod n → k) (l-1)) = ξ*((Pi.single (j+1) (1:k) : ZMod n → k) l)
        simp [Pi.single_apply,hh]
      have h := hY _ hj
      rw [he] at h
      simpa only [smul_smul,inv_mul_cancel₀ hξ,one_smul] using W.smul_mem ξ⁻¹ h
    have hiter (m : ℕ) : Pi.single (i+(m : ZMod n)) (1:k) ∈ W := by
      induction m with
      | zero => simpa using hsingle
      | succ m ih => simpa only [Nat.cast_succ,add_assoc] using hshift _ ih
    have hmem (j : ZMod n) : Pi.single j (1:k) ∈ W := by
      simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using hiter (j-i).val
    apply Submodule.eq_top_iff'.mpr
    intro z
    have hz : z = ∑ j : ZMod n, z j • Pi.single j (1:k) := by
      ext j
      simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul,ite_mul,mul_ite]
    rw [hz]
    exact W.sum_mem fun j _ => W.smul_mem _ (hmem j)
