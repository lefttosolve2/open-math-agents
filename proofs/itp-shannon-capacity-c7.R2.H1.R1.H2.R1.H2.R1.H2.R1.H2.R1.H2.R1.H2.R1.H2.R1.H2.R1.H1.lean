import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Acelogic
namespace ProjectedTuran
open Classical Finset SimpleGraph Fintype Filter Topology
open scoped BigOperators
noncomputable section
noncomputable def nearCount {W A : Type*} [Fintype W]
    (alphabet : SimpleGraph A) (p : W → A) : ℕ := by
  classical
  exact #{z : W × W | ¬alphabet.Adj (p z.1) (p z.2)}

/-- A clique of sampled words projects injectively to a clique of symbols. -/
private theorem free_pullback {W A : Type*} (G : SimpleGraph A) (p : W → A) {r : ℕ}
    (free : G.CliqueFree r) : (G.comap p).CliqueFree r := by
  classical
  intro s hs
  have inject : Set.InjOn p (s : Set W) := by
    intro x hx y hy eq
    by_contra ne
    have adj : G.Adj (p x) (p y) := hs.1 hx hy ne
    exact G.irrefl (eq ▸ adj)
  apply free (s.image p)
  refine ⟨?_,(card_image_of_injOn inject).trans hs.2⟩
  intro a ha b hb ne
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact hs.1 hx hy (fun eq => ne (congrArg p eq))

/-- Weighted Turán inequality for realizable ordered pair counts. The alphabet
may itself be a block alphabet, and the map need not be injective. -/
theorem collision {W A : Type*} [Fintype W] (G : SimpleGraph A) (p : W → A)
    {r : ℕ} (hr : 0 < r) (free : G.CliqueFree (r+1)) :
    Fintype.card W ^ 2 ≤ r * nearCount G p := by
  classical
  let H := G.comap p
  let m := Fintype.card W
  have edges : H.edgeFinset.card ≤ (turanGraph m r).edgeFinset.card := by
    rw [card_edgeFinset_turanGraph]
    exact (free_pullback G p free).card_edgeFinset_le
  have bound := (Nat.mul_le_mul_left (2*r) edges).trans mul_card_edgeFinset_turanGraph_le
  have split : 2 * H.edgeFinset.card + nearCount G p = m^2 := by
    rw [two_mul_card_edgeFinset]
    dsimp only [nearCount]
    simpa [m,sq,H,SimpleGraph.comap_adj] using (card_filter_add_card_filter_not (s := (univ : Finset (W × W)))
      (fun z => H.Adj z.1 z.2))
  have account := congrArg (r * ·) split
  rw [Nat.mul_add] at account
  rw [Nat.sub_one_mul] at bound
  have pos : m^2 ≤ r*m^2 := Nat.le_mul_of_pos_left _ hr
  change m^2 ≤ r * nearCount G p
  have same : r * (2 * H.edgeFinset.card) = 2 * r * H.edgeFinset.card := by ring
  omega


/-- Replacing each atom by its integer multiplicity turns ordered pair
counting into the corresponding quadratic form, including diagonal pairs. -/
theorem integer_weights {W A : Type*} [Fintype W] (G : SimpleGraph A)
    (p : W → A) (m : W → ℕ) {r : ℕ}
    (hr : 0 < r) (free : G.CliqueFree (r+1)) :
    (∑ x, m x)^2 ≤ r * ∑ x, ∑ y, if G.Adj (p x) (p y) then 0 else m x*m y := by
  classical
  let X := (x : W) × Fin (m x)
  have h := collision (W:=X) G (fun x => p x.1) hr free
  have copies (f : W → ℕ) : (∑ z : X, f z.1) = ∑ x, m x*f x := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro x _
    change (∑ _ : Fin (m x), f x) = m x*f x
    simp
  let hit (x y : W) : ℕ := if ¬G.Adj (p x) (p y) then 1 else 0
  have count : nearCount (W:=X) G (fun x => p x.1) =
      ∑ x, ∑ y, if G.Adj (p x) (p y) then 0 else m x*m y := by
    unfold nearCount
    rw [card_filter, Fintype.sum_prod_type]
    change (∑ x : X, ∑ y : X, hit x.1 y.1) = _
    calc
      _ = ∑ x : X, ∑ y, m y * hit x.1 y :=
        Finset.sum_congr rfl (fun x _ => copies (hit x.1))
      _ = ∑ x, m x * ∑ y, m y * hit x y := copies (fun x => ∑ y, m y * hit x y)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hxy : G.Adj (p x) (p y) <;> simp [hit,hxy]
  simpa [count, X, Fintype.card_sigma] using h

/-- Real weights follow by scaling the integer inequality and passing to
the limit along the rounded multiplicities floor(t*w x). -/
theorem weighted {W A : Type*} [Fintype W] (G : SimpleGraph A)
    (p : W → A) (w : W → ℝ) (hw : ∀ x, 0≤w x)
    {r : ℕ} (hr : 0 < r) (free : G.CliqueFree (r+1)) :
    (∑ x,w x)^2 ≤ (r:ℝ)*∑ x, ∑ y, if G.Adj (p x) (p y) then 0 else w x*w y := by
  classical
  let m (t : ℝ) (x : W) := ⌊w x*t⌋₊
  let v (t : ℝ) (x : W) := (m t x:ℝ)/t
  have lim (x : W) : Tendsto (fun t => v t x) atTop (𝓝 (w x)) :=
    tendsto_nat_floor_mul_div_atTop (hw x)
  have near (x y : W) : Tendsto
      (fun t => if G.Adj (p x) (p y) then 0 else v t x*v t y) atTop
      (𝓝 (if G.Adj (p x) (p y) then 0 else w x*w y)) := by
    by_cases h : G.Adj (p x) (p y)
    · simp [h]
    · simpa [h] using (lim x).mul (lim y)
  apply le_of_tendsto_of_tendsto' ((tendsto_finsetSum _ fun x _ => lim x).pow 2)
    (tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ =>
      tendsto_finsetSum _ fun y _ => near x y))
  intro t
  have h := integer_weights G p (m t) hr free
  have casted : (∑ x,(m t x:ℝ))^2 ≤ (r:ℝ) * ∑ x, ∑ y,
      if G.Adj (p x) (p y) then 0 else (m t x:ℝ)*(m t y:ℝ) := by exact_mod_cast h
  have div := div_le_div_of_nonneg_right casted (sq_nonneg t)
  dsimp only [v]
  rw [← Finset.sum_div, div_pow]
  convert div using 1
  rw [mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  by_cases e : G.Adj (p x) (p y) <;> simp [e,div_mul_div_comm,pow_two]

end
end ProjectedTuran

open OMA.S_itp_shannon_capacity_c7 SimpleGraph Finset
theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n S r I w hw
  let G := strongPow (cycleGraph 7) r
  let p (x : S) : Fin r → Fin 7 := fun i => x.val (I i)
  have pos : 0<G.indepNum := by
    let x : Fin r → Fin 7 := fun _ => 0
    have hi : G.IsIndepSet ({x} : Finset _ ) := by simp
    have one : 1≤G.indepNum := by simpa using hi.card_le_indepNum
    omega
  have free : Gᶜ.CliqueFree (G.indepNum+1) := by
    intro s hs
    have c := hs.isClique.card_le_cliqueNum
    rw [cliqueNum_compl,hs.card_eq] at c
    omega
  have bound := ProjectedTuran.weighted Gᶜ p w hw pos free
  convert bound using 2
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have e : ¬Gᶜ.Adj (p x) (p y) ↔ ∀ i, p x i = p y i ∨ (cycleGraph 7).Adj (p x i) (p y i) := by
    simp only [SimpleGraph.compl_adj,G,strongPow]
    by_cases h : p x = p y
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, true_and, not_not]
  by_cases h : Gᶜ.Adj (p x) (p y)
  · simp [h,show ¬(∀ i, p x i = p y i ∨ _) from fun b => e.mpr b h,p]
  · simp [h,e.mp h,p]
