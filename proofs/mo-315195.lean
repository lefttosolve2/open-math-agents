import OMAStatements.S_mo_315195
import Mathlib
open OMA.S_mo_315195
private theorem twice : half + half = 0 := by
  unfold half
  rw [← AddCircle.coe_add]
  norm_num
private theorem hn : half ≠ 0 := by
  unfold half
  rw [ne_eq, not_congr (AddCircle.coe_eq_zero_iff (1 : ℝ))]
  push_neg
  intro n
  norm_num
  intro he
  have h₀ : (0 : ℝ) < n := by linarith
  have h₁ : (n : ℝ) < 1 := by linarith
  norm_cast at h₀ h₁
  omega
private theorem sp (v : P) (i : ℤ) : (shift v)^i = shift (i • v) := by
  let F : Multiplicative P →* Equiv.Perm P := { toFun := fun x => shift x.toAdd, map_one' := by ext p <;> simp [shift], map_mul' := by intro x y; ext p <;> simp [shift,add_comm,add_left_comm,add_assoc] }
  exact (map_zpow F (Multiplicative.ofAdd v) i).symm
private theorem latticeApply (i j : ℤ) (p : P) : (lat i j).val p = p + ((i:ℝ),(j:ℝ)) := by
  have hg : glide^(2:ℤ) = shift (0,1) := by
    rw [show (2:ℤ) = ((2:ℕ):ℤ) by decide,zpow_natCast,pow_two]
    ext p <;> simp [glide,shift] <;> ring
  simp only [lat,Subgroup.coe_mul,Subgroup.coe_zpow,zpow_mul,hg,sp,Equiv.Perm.mul_apply]
  ext <;> simp [shift,add_assoc]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315195.main) := by
  intro hal
  obtain ⟨h,hh⟩ := hal (MonoidHom.fst _ _) (fun g => ⟨(g,1),rfl⟩) (by intros; rfl) (by intros; simp [act₀,latticeApply] <;> rfl) (by intros; ext <;> simp [act₁,latticeApply,shift] <;> ring)
  let p : C × C × C := (0,0,0)
  have ha : a (a p) = p := by simp [p,a,twice]
  have hq : q₀ (a p) = q₀ p := by simp [q₀, ha, Set.pair_comm]
  have he : q₁ (T (a p)) = q₁ (T p) := by
    rw [← hh, ← hh]
    congr 1
    apply congrArg h
    apply Subtype.ext
    exact hq
  have hm : T (a p) ∈ q₁ (T p) := he ▸ Set.mem_insert _ _
  simpa [p,T,a,b,q₁,hn,Ne.symm hn] using hm
