import OMAStatements.S_mo_346534
import Mathlib
open Filter Topology OMA.S_mo_346534
private theorem hw (n : ℕ) : 0 < w n := by unfold w; positivity
private theorem sW : Summable w := by
  unfold w
  simp only [pow_succ]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).mul_right (1/2)
private theorem hnull : Tendsto w atTop (𝓝 0) := sW.tendsto_atTop_zero
private theorem hiso (n : ℕ) : IsOpen ({(n : X)} : Set X) := by
  exact ENat.isOpen_singleton (WithTop.coe_ne_top)
private theorem hco : Tendsto (fun n : ℕ => (n : X)) atTop (𝓝 ⊤) := by
  exact WithTop.tendsto_coe_atTop
private noncomputable def spike (n : ℕ) := ({(n : X)} : Set X).indicator (fun _ => (1:ℝ))
private theorem hsp (n : ℕ) : Continuous (spike n) := by
  have h : IsClopen ({(n:X)} : Set X) := ⟨isClosed_singleton, hiso n⟩
  exact h.continuous_indicator continuous_const
private noncomputable def G (n : ℕ) (p : X × X) := w n * spike n p.1 * spike n p.2
private noncomputable def K (p : X × X) := ∑' n, G n p
private theorem hK : Continuous K := by
  apply continuous_tsum (u := w)
  · intro n
    unfold G
    exact (continuous_const.mul ((hsp n).comp continuous_fst)).mul ((hsp n).comp continuous_snd)
  · exact sW
  · intro n p
    simp only [G, spike, Set.indicator]; split_ifs <;> simp [abs_of_pos (hw n), (hw n).le]
private theorem hKval (n m : ℕ) : K (n,m) = if n=m then w n else 0 := by
  unfold K
  rw [tsum_eq_single n]
  · by_cases h : n=m
    · subst m; simp [G,spike]
    · simp [G,spike,h,Ne.symm h]
  · intro b hb
    simp [G,spike, Ne.symm hb]
private theorem key {L : X × X → ℝ} {A : ℕ → ℝ} (h : Represents L (fun f n => A n * f n)) (n m : ℕ) : w m * L (n,m) = if n=m then A n else 0 := by
  let f : ℕ → ℝ := fun i => if i=m then 1 else 0
  have hf : SqInt f := by
    apply summable_of_ne_finset_zero (s := {m})
    intro b hb
    simp_all [f]
  have ht := (h f hf n).tsum_eq
  rw [tsum_eq_single m] at ht
  · simpa [f,mul_ite] using ht
  · intro b hb; simp [f,hb]
theorem OMA.solution : type_of% @OMA.S_mo_346534.main := by
  refine ⟨fun n => w n ^ 2, fun n => sq_pos_of_pos (hw n), by simpa using hnull.pow 2, ⟨K,hK,?_⟩, ?_⟩
  · intro f hf n
    convert hasSum_single (f := fun m : ℕ => w m * K (n,m) * f m) n (fun b hb => by simp [hKval,Ne.symm hb]) using 1
    simp [hKval,pow_two]
  · rintro ⟨L,hL,h⟩
    have hd (n : ℕ) : L (n,n) = 1 := by
      have hh := key h n n
      simp [Real.sqrt_sq (hw n).le] at hh
      exact (mul_left_cancel₀ (hw n).ne' (by simpa using hh : w n * L (n,n) = w n * 1))
    have ho (n : ℕ) : L (n,((n+1 : ℕ) : X)) = 0 := by
      have hh := key h n (n+1)
      rw [if_neg (Nat.ne_of_lt (Nat.lt_succ_self n))] at hh
      exact (mul_eq_zero.mp hh).resolve_left (hw _).ne'
    have h1 := (hL.tendsto (⊤,⊤)).comp (hco.prodMk_nhds hco)
    have h2 := (hL.tendsto (⊤,⊤)).comp (hco.prodMk_nhds (hco.comp (tendsto_add_atTop_nat 1)))
    change Tendsto (fun n : ℕ => L (n,n)) atTop _ at h1
    change Tendsto (fun n : ℕ => L (n,((n+1 : ℕ) : X))) atTop _ at h2
    simp only [hd] at h1
    simp only [ho] at h2
    have e1 := tendsto_nhds_unique tendsto_const_nhds h1
    have e2 := tendsto_nhds_unique tendsto_const_nhds h2
    linarith
