import OMAReductions.R_oeis_a401670_R1

namespace OMA.R_oeis_a401670_R1_H1_R1

open Filter OMA.S_oeis_a401670
open scoped Topology

/-- Cut a free square into k-squared blocks and complete each partial matching in one layer. -/
def H1 : Prop := ∀ n k : ℕ, 0 < n → 0 < k →
    tilingCount false (k*n) ≤
      (8^(8*n) * tilingCount false (n+1)) ^ (k^2)

/-- Cutting the torus along its seams and completing each boundary pattern costs one layer. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
    tilingCount true n ≤ 8^(8*n) * tilingCount false (n+1)

/-- Removing the free boundary restriction embeds each free matching into the toroidal matchings. -/
lemma free_le_torus (n : ℕ) : tilingCount false n ≤ tilingCount true n := by
  unfold tilingCount
  apply Nat.card_le_card_of_injective
    (fun m => ⟨m.val, m.property.1, fun u => ⟨(m.property.2 u).1,
      Or.inl (by simpa [Near] using (m.property.2 u).2.1),
      Or.inl (by simpa [Near] using (m.property.2 u).2.2)⟩⟩)
  intro a b h
  apply Subtype.ext
  injection h

/-- Independent tilings of the k-squared blocks give distinct tilings of the large free square. -/
lemma free_pack (k n : ℕ) : tilingCount false n ^ (k^2) ≤ tilingCount false (k*n) := by
  classical
  let M (i : ℕ) := {mate : Cell i → Cell i // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧ Near false i (mate u).1 u.1 ∧ Near false i (mate u).2 u.2}
  let axis : Fin k × Fin (2*n) ≃ Fin (2*(k*n)) :=
    finProdFinEquiv.trans (finCongr (by ring))
  let board : (Fin k × Fin k) × Cell n ≃ Cell (k*n) :=
    (Equiv.prodProdProdComm _ _ _ _).trans (axis.prodCongr axis)
  have pos (i : Fin k) (x : Fin (2*n)) : (axis (i,x)).val = x.val+(2*n)*i.val := rfl
  have close (i : Fin k) (x y : Fin (2*n)) (h : Near false n x y) :
      Near false (k*n) (axis (i,x)) (axis (i,y)) := by
    apply Or.inl
    rw [pos,pos,Nat.dist_add_add_right]
    simpa [Near] using h
  let embed (f : (Fin k × Fin k) → M n) : M (k*n) :=
    ⟨fun v => board ((board.symm v).1, (f (board.symm v).1).1 (board.symm v).2), by
      intro v
      obtain ⟨⟨i,u⟩,rfl⟩ := board.surjective v
      simp [(f i).property.1 u], by
      intro v
      obtain ⟨⟨i,u⟩,rfl⟩ := board.surjective v
      simp only [Equiv.symm_apply_apply]
      obtain ⟨ne,hx,hy⟩ := (f i).property.2 u
      exact ⟨fun h => ne (congrArg Prod.snd (board.injective h)),close i.1 _ _ hx,close i.2 _ _ hy⟩⟩
  have inj : Function.Injective embed := by
    intro f g h
    funext i
    apply Subtype.ext
    funext u
    have hfun := congrArg (fun m : M (k*n) => m.1 (board (i,u))) h
    dsimp [embed] at hfun
    simp only [Equiv.symm_apply_apply] at hfun
    exact congrArg Prod.snd (board.injective hfun)
  have h := Nat.card_le_card_of_injective embed inj
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fin] at h
  simpa only [pow_two,tilingCount,M] using h

/-- A single consistent packing/cutting estimate bounds every finite-volume pressure by the
same supremum and controls both errors by the perimeter. -/
lemma surface (f t : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hf : ∀ n, 0 ≤ f n)
    (hpack : ∀ n k : ℕ, 0<n → 0<k →
      (n:ℝ)^2 * f k ≤ (k:ℝ)^2 * (b*n + f (n+1)))
    (htor : ∀ n : ℕ, 0<n → f n ≤ t n ∧ t n ≤ b*n+f (n+1)) :
    ∃ s C : ℝ,
      Tendsto (fun n : ℕ => f n / (4*(n:ℝ)^2)) atTop (𝓝 s) ∧
      ∀ n : ℕ, 1 ≤ n → |t n - 4*s*(n:ℝ)^2| ≤ C*n := by
  let S : Set ℝ := {x | ∃ k : ℕ, 0 < k ∧ x = f k/(4*(k:ℝ)^2)}
  have Sne : S.Nonempty := ⟨_,1,by decide,rfl⟩
  have upper (n : ℕ) (hn : 0<n) : ∀ x ∈ S, x ≤ (b*n+f (n+1))/(4*(n:ℝ)^2) := by
    rintro x ⟨k,hk,rfl⟩
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith [hpack n k hn hk]
  have Sb : BddAbove S := ⟨_, upper 1 (by decide)⟩
  let s := sSup S
  have fhi (n : ℕ) (hn : 0<n) : f n ≤ 4*s*(n:ℝ)^2 := by
    have h := le_csSup Sb (show f n/(4*(n:ℝ)^2) ∈ S from ⟨n,hn,rfl⟩)
    change f n / (4*(n:ℝ)^2) ≤ s at h
    have := (div_le_iff₀ (by positivity)).1 h
    linarith
  have slo (n : ℕ) (hn : 0<n) : 4*s*(n:ℝ)^2 ≤ b*n + f (n+1) := by
    have h : s ≤ (b*n+f (n+1))/(4*(n:ℝ)^2) := csSup_le Sne (upper n hn)
    have := (le_div_iff₀ (by positivity)).1 h
    linarith
  have hs : 0 ≤ s := by
    have h := fhi 1 (by decide)
    norm_num at h
    linarith [hf 1]
  let C := 12*s+b
  have lower (n : ℕ) (hn : 0<n) : 4*s*(n:ℝ)^2 - C*n ≤ f n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · dsimp [C]
      norm_num
      linarith [hf 1]
    · have h := slo m hm
      push_cast
      dsimp [C]
      nlinarith [mul_nonneg hs (Nat.cast_nonneg (α := ℝ) m)]
  have close (n : ℕ) (hn : 0 < n) : |f n - 4*s*(n:ℝ)^2| ≤ C*n := by
    rw [abs_of_nonpos (sub_nonpos.mpr (fhi n hn))]
    linarith [lower n hn]
  refine ⟨s,C,?_,?_⟩
  · have z : Tendsto (fun n : ℕ => C/(4*(n:ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    rw [Metric.tendsto_atTop] at z ⊢
    intro e he
    obtain ⟨K,hK⟩ := z e he
    refine ⟨max K 1,?_⟩
    intro n hn
    have hn' : 0<n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right ..).trans hn)
    have hp : (0:ℝ)<n := by exact_mod_cast hn'
    specialize hK n ((le_max_left ..).trans hn)
    rw [Real.dist_eq,sub_zero] at hK
    rw [Real.dist_eq]
    calc
      |f n / (4*(n:ℝ)^2)-s| = |f n-4*s*(n:ℝ)^2|/(4*(n:ℝ)^2) := by
        have eq : f n / (4*(n:ℝ)^2)-s = (f n-4*s*(n:ℝ)^2)/(4*(n:ℝ)^2) := by
          field_simp
        rw [eq, abs_div, abs_of_pos (show 0 < 4*(n:ℝ)^2 by positivity)]
      _ ≤ (C*n)/(4*(n:ℝ)^2) := div_le_div_of_nonneg_right (close n hn') (by positivity)
      _ = C/(4*(n:ℝ)) := by field_simp
      _ ≤ |C/(4*(n:ℝ))| := le_abs_self _
      _ < e := hK
  · intro n hn
    obtain ⟨ht1,ht2⟩ := htor n hn
    have hsucc := fhi (n+1) (by omega)
    push_cast at hsucc
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    rw [abs_le]
    constructor
    · linarith [lower n hn]
    · dsimp [C]
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hn')]

theorem main : H1 → H2 → OMA.R_oeis_a401670_R1.H1 := by
  intro hpack htor
  have pos (w : Bool) (n : ℕ) : (0:ℝ) < tilingCount w n := by
    exact_mod_cast OMA.R_oeis_a401670_R1.count_pos w n
  apply surface (fun n => Real.log (tilingCount false n : ℝ))
    (fun n => Real.log (tilingCount true n : ℝ)) (8*Real.log 8) (by positivity)
    (fun _ => Real.log_natCast_nonneg _)
  · intro n k hn hk
    have hcast : (tilingCount false k : ℝ)^(n^2) ≤
        ((8:ℝ)^(8*n) * tilingCount false (n+1))^(k^2) := by
      have h := free_pack n k
      rw [Nat.mul_comm n k] at h
      exact_mod_cast h.trans (hpack n k hn hk)
    have h := Real.log_le_log (pow_pos (pos false k) _) hcast
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (pos false _).ne', Real.log_pow] at h
    push_cast at h
    linarith
  · intro n hn
    have h1 := free_le_torus n
    have h2 := htor n hn
    refine ⟨Real.log_le_log (pos false n) (by exact_mod_cast h1),?_⟩
    have hcast : (tilingCount true n : ℝ) ≤ (8:ℝ)^(8*n)*tilingCount false (n+1) := by
      exact_mod_cast h2
    have h := Real.log_le_log (pos true n) hcast
    rw [Real.log_mul (by positivity) (pos false _).ne',Real.log_pow] at h
    push_cast at h
    linarith

end OMA.R_oeis_a401670_R1_H1_R1
