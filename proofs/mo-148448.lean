import OMAStatements.S_mo_148448

namespace LayerWalk148448

open OMA.S_mo_148448 Filter

private theorem spos (u : ℕ → ℕ) (k : ℕ) : 0 < (size u k : ℝ) := by
  have : 0 < size u k := by unfold size; split <;> omega
  exact_mod_cast this

private theorem descend (u : ℕ → ℕ) (k : ℕ) (i : Fin (size u k)) :
    ∃ w : (graph u).Walk ⟨k,i⟩ (base u 0), w.length = k := by
  induction k with
  | zero =>
    have hi : i = (base u 0).2 := by apply Fin.ext; have := i.isLt; simp [size] at this; simp [base]; omega
    subst i
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (base u k).2
    have e : (graph u).Adj ⟨k+1,i⟩ ⟨k,(base u k).2⟩ := Or.inr rfl
    exact ⟨w.cons e, by simp [hw]⟩

private theorem levelBound {u : ℕ → ℕ} {a b : Vertex u} (w : (graph u).Walk a b) :
    a.1 ≤ b.1 + w.length := by
  induction w with
  | nil => simp
  | @cons a b c e w ih =>
    have h : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := e
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem geometry (u : ℕ → ℕ) : (graph u).Connected ∧
    (∀ v, ((graph u).neighborSet v).Finite) ∧
    ∀ v, (graph u).dist (base u 0) v = v.1 := by
  have reach (a : Vertex u) : (graph u).Reachable a (base u 0) :=
    ⟨(descend u a.1 a.2).choose⟩
  let : Nonempty (Vertex u) := ⟨base u 0⟩
  refine ⟨⟨fun a b => (reach a).trans (reach b).symm⟩, ?_, ?_⟩
  · intro a
    let layer (k : ℕ) := Set.range (fun i : Fin (size u k) => (⟨k,i⟩ : Vertex u))
    have fin (k : ℕ) : (layer k).Finite := Set.finite_range _
    apply ((fin (a.1-1)).union (fin (a.1+1))).subset
    rintro ⟨k,i⟩ h
    change a.1 + 1 = k ∨ k + 1 = a.1 at h
    rcases h with h | h
    · right; subst k; exact ⟨i,rfl⟩
    · left; have he : a.1 - 1 = k := by omega
      unfold layer; rw [he]; exact ⟨i,rfl⟩
  · intro a
    rw [SimpleGraph.dist_comm]
    obtain ⟨w, hw⟩ := descend u a.1 a.2
    obtain ⟨z,hz⟩ := (reach a).exists_walk_length_eq_dist
    exact le_antisymm ((graph u).dist_le w |>.trans hw.le) (by rw [← hz]; simpa [base] using levelBound z)

private theorem step_mono (u : ℕ → ℕ) {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) (k : ℕ) :
    step u f k ≤ step u g k := by
  cases k with
  | zero => exact h 1
  | succ k =>
    apply div_le_div_of_nonneg_right _ (add_pos (spos u k) (spos u (k+2))).le
    exact add_le_add (mul_le_mul_of_nonneg_left (h k) (spos u k).le)
      (mul_le_mul_of_nonneg_left (h (k+2)) (spos u (k+2)).le)

private theorem affine (u : ℕ → ℕ) (f : ℕ → ℝ) (a b : ℝ) (k : ℕ) :
    step u (fun i => a + b * f i) k = a + b * step u f k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [step]
    field_simp [ne_of_gt (add_pos (spos u k) (spos u (k+2)))]
    ring

private theorem cstep (u : ℕ → ℕ) (a : ℝ) (k : ℕ) : step u (fun _ => a) k = a := by
  simpa using affine u (fun _ => 0) a 0 k

private theorem hbounds (u : ℕ → ℕ) (t k : ℕ) : 0 ≤ hit u t k ∧ hit u t k ≤ 1 := by
  induction t generalizing k with
  | zero => simp [hit]; split <;> norm_num
  | succ t ih =>
    cases k with
    | zero => norm_num [hit]
    | succ k =>
      exact ⟨(cstep u 0 _).symm.le.trans (step_mono u (fun i => (ih i).1) _),
        (step_mono u (fun i => (ih i).2) _).trans (cstep u 1 _).le⟩

private theorem hmono (u : ℕ → ℕ) (t k : ℕ) : hit u t k ≤ hit u (t+1) k := by
  induction t generalizing k with
  | zero =>
    cases k with
    | zero => simp [hit]
    | succ k => exact (hbounds u 1 _).1
  | succ t ih =>
    cases k with
    | zero => exact le_rfl
    | succ k => exact step_mono u ih _

private theorem recurrent (u : ℕ → ℕ)
    (pinch : ∀ N, ∃ k ≥ N, size u k = 1 ∧ size u (k+1) = 1) :
    Tendsto (fun t => hit u t 1) atTop (nhds 1) := by
  let H (k : ℕ) : ℝ := ⨆ t, hit u t k
  have hb (k : ℕ) : BddAbove (Set.range (fun t => hit u t k)) :=
    ⟨1,by rintro _ ⟨t,rfl⟩; exact (hbounds u t k).2⟩
  have lim (k : ℕ) : Tendsto (fun t => hit u t k) atTop (nhds (H k)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun t => hmono u t k)) (hb k)
  have Hle (k : ℕ) : H k ≤ 1 := ciSup_le fun t => (hbounds u t k).2
  have Hge (k : ℕ) : 0 ≤ H k := (hbounds u 0 k).1.trans (le_ciSup (hb k) 0)
  have H0 : H 0 = 1 := le_antisymm (Hle 0) (le_ciSup (hb 0) 0)
  have harm (k : ℕ) : H (k+1) = step u H (k+1) := by
    apply tendsto_nhds_unique ((lim (k+1)).comp (tendsto_add_atTop_nat 1))
    exact ((tendsto_const_nhds.mul (lim k)).add
      (tendsto_const_nhds.mul (lim (k+2)))).div_const _
  let current (k : ℕ) : ℝ := (H (k+1)-H k) * size u k * size u (k+1)
  have const (k : ℕ) : current k = current 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have he := (eq_div_iff (ne_of_gt (add_pos (spos u k) (spos u (k+2))))).mp (harm k)
      dsimp [current]
      linear_combination -(size u (k+1) : ℝ) * he
  have Jle : current 0 ≤ 0 := by
    dsimp [current]; rw [H0]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Hle 1)) (spos u 0).le) (spos u 1).le
  have anti : Antitone H := antitone_nat_of_succ_le fun k => by
    by_contra! bad
    have hp : 0 < current k := mul_pos (mul_pos (sub_pos.mpr bad) (spos u k)) (spos u (k+1))
    linarith [const k]
  have tail := tendsto_atTop_ciInf anti (show BddBelow (Set.range H) from
    ⟨0,by rintro _ ⟨k,rfl⟩; exact Hge k⟩)
  have diff : Tendsto (fun k => H (k+1)-H k) atTop (nhds 0) := by
    simpa using (tail.comp (tendsto_add_atTop_nat 1)).sub tail
  have J : current 0 = 0 := by
    apply le_antisymm Jle
    by_contra! hj
    obtain ⟨N,hN⟩ := eventually_atTop.mp (diff.eventually (lt_mem_nhds hj))
    obtain ⟨k,hk,hu,hv⟩ := pinch N
    have e := const k
    simp only [current,hu,hv,Nat.cast_one,mul_one] at e
    exact (hN k hk).ne' e
  have zero : H 1 - H 0 = 0 := by
    apply (mul_eq_zero.mp ((mul_eq_zero.mp J).resolve_right (ne_of_gt (spos u 1)))).resolve_right
    exact ne_of_gt (spos u 0)
  have : H 1 = 1 := by linarith
  simpa [this] using lim 1

private theorem iter_mono (u : ℕ → ℕ) {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) (t k : ℕ) :
    ((step u)^[t] f) k ≤ ((step u)^[t] g) k := by
  induction t generalizing k with
  | zero => exact h _
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    exact step_mono u ih k

private theorem iter_affine (u : ℕ → ℕ) (f : ℕ → ℝ) (a b : ℝ) (t k : ℕ) :
    ((step u)^[t] (fun i => a + b * f i)) k = a + b * ((step u)^[t] f) k := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    rw [funext ih,affine]

private theorem driftIter (u : ℕ → ℕ) (v : ℕ → ℝ) (h : ∀ k, v k + 1 ≤ step u v k)
    (t k : ℕ) : v k + t ≤ ((step u)^[t] v) k := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have e := step_mono u (fun i => by simpa [add_comm] using ih i) k
      (f := fun i => (t:ℝ) + 1 * v i) (g := (step u)^[t] v)
    rw [affine] at e
    push_cast
    linarith [h k]

private theorem upper (u : ℕ → ℕ) (t : ℕ) : distanceMean u t ≤ t := by
  have bound (n k : ℕ) : ((step u)^[n] (fun i => (i:ℝ))) k ≤ n + k := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      cases k with
      | zero =>
        change ((step u)^[n] (fun i => (i:ℝ))) 1 ≤ _
        simpa using ih 1
      | succ k =>
        simp only [step]
        apply (div_le_iff₀ (add_pos (spos u k) (spos u (k+2)))).mpr
        have e := add_le_add (mul_le_mul_of_nonneg_left (ih k) (spos u k).le)
          (mul_le_mul_of_nonneg_left (ih (k+2)) (spos u (k+2)).le)
        push_cast at *
        nlinarith [spos u k]
  simpa [distanceMean] using bound t 0

private theorem localMean {u v : ℕ → ℕ} (N : ℕ) (h : ∀ i ≤ N, v i = u i) :
    ∀ t k : ℕ, k+t ≤ N → ((step v)^[t] (fun i => (i:ℝ))) k =
      ((step u)^[t] (fun i => (i:ℝ))) k := by
  have eqs (i : ℕ) (hi : i ≤ N) : size v i = size u i := by simp [size,h i hi]
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro k hk
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    cases k with
    | zero => exact ih 1 (by omega)
    | succ k =>
      simp only [step,eqs k (by omega),eqs (k+2) (by omega),ih k (by omega),ih (k+2) (by omega)]

private noncomputable def slope (u : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1 + (size u k : ℝ) * (1+slope u k) / size u (k+2)

private theorem slope_pos (u : ℕ → ℕ) (k : ℕ) : 0 < slope u k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    rw [slope]
    exact add_pos zero_lt_one (div_pos (mul_pos (spos u k) (add_pos zero_lt_one ih)) (spos u (k+2)))

private def extend (u : ℕ → ℕ) (m B : ℕ) : ℕ → ℕ
  | 0 => u 0
  | 1 => u 1
  | k+2 => if k < m then u (k+2) else B*(extend u m B k+1)

private theorem fastExt (u : ℕ → ℕ) (m N : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : ℕ → ℕ, (∀ k ≤ m, g k = u k) ∧
      ∃ t ≥ N, (1-2*δ)*t ≤ distanceMean g t := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max (1+slope u m) (2+δ) / δ)
  have big : max (1+slope u m) (2+δ) ≤ δ * (B:ℝ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hB |>.le
  let g := extend u m B
  have pre (k : ℕ) (hk : k ≤ m+1) : g k = u k := by
    match k with
    | 0 => rfl
    | 1 => rfl
    | k+2 => exact if_pos (by omega)
  have same (k : ℕ) (hk : k ≤ m+1) : size g k = size u k := by simp [size,pre k hk]
  have growth (k : ℕ) (hk : m ≤ k) : (B:ℝ)*size g k ≤ size g (k+2) := by
    have w : size g k ≤ g k+1 := by simp [size]; split <;> omega
    have e : g (k+2) = B*(g k+1) := if_neg (by omega)
    exact_mod_cast (show B*size g k ≤ size g (k+2) by
      simp only [size,Nat.add_eq_zero_iff,OfNat.ofNat_ne_zero,and_false,if_false]
      rw [e]
      exact (Nat.mul_le_mul_left B w).trans (Nat.le_succ _))
  let D (k : ℕ) := if k ≤ m then slope u k else 1+δ
  let V (k : ℕ) := ∑ i ∈ Finset.range k, D i
  have vd (k : ℕ) : V (k+1) = V k + D k := Finset.sum_range_succ _ _
  have dpos (k : ℕ) : 0 < D k := by dsimp [D]; split <;> first | exact slope_pos _ _ | linarith
  have outward (k : ℕ) : (size g k : ℝ)*(1+D k) ≤ (size g (k+2):ℝ)*(D (k+1)-1) := by
    by_cases hk : k < m
    · rw [same k (by omega),same (k+2) (by omega)]
      simp only [D,if_pos (show k ≤ m by omega),if_pos (show k+1 ≤ m by omega),slope]
      field_simp [ne_of_gt (spos u (k+2))]
      linarith
    · have e : 1+D k ≤ δ*(B:ℝ) := by
        by_cases he : k=m
        · simpa [D,he] using (le_max_left (1+slope u m) (2+δ)).trans big
        · simpa [D,if_neg (show ¬ k ≤ m by omega),show 1+(1+δ)=2+δ by ring] using
            (le_max_right (1+slope u m) (2+δ)).trans big
      have h1 := mul_le_mul_of_nonneg_left e (spos g k).le
      have h2 := mul_le_mul_of_nonneg_left (growth k (by omega)) hδ.le
      simp only [D,if_neg (show ¬ k+1 ≤ m by omega),add_sub_cancel_left] at ⊢
      dsimp [D] at h1
      linarith only [h1,h2]
  have drift (k : ℕ) : V k + 1 ≤ step g V k := by
    cases k with
    | zero => simp [step,V,D,slope]
    | succ k =>
      apply (le_div_iff₀ (add_pos (spos g k) (spos g (k+2)))).mpr
      rw [vd (k+1),vd k]
      linarith only [outward k]
  have vm : Monotone V := monotone_nat_of_le_succ fun k => by rw [vd]; linarith [dpos k]
  let A := V (m+1)
  have cap (k : ℕ) : V k ≤ A + (1+δ)*k := by
    induction k with
    | zero => simpa [A] using vm (Nat.zero_le (m+1))
    | succ k ih =>
      by_cases hk : k ≤ m
      · exact (vm (show k+1 ≤ m+1 by omega)).trans
          (le_add_of_nonneg_right (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
      · rw [vd,show D k = 1+δ from if_neg hk,Nat.cast_succ]
        linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (A/δ)
  let t := max n N
  have ht : A ≤ δ*(t:ℝ) := by
    have e := (div_lt_iff₀ hδ).mp hn
    have e' : (n:ℝ) ≤ t := by exact_mod_cast le_max_left n N
    nlinarith
  have low := driftIter g V drift t 0
  have high := iter_mono g cap t 0
  rw [iter_affine] at high
  have vzero : V 0 = 0 := Finset.sum_range_zero _
  rw [vzero,zero_add] at low
  change _ ≤ A+(1+δ)*distanceMean g t at high
  refine ⟨g,fun k hk => pre k (by omega),t,le_max_right _ _,?_⟩
  have non : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr (upper g t))]

private def Good (j : ℕ) (f : ℕ → ℕ) : Prop :=
  (∃ t ≥ j, (1-2*(1/((j:ℝ)+1)))*t ≤ distanceMean f t) ∧
  ∃ k ≥ j, size f k = 1 ∧ size f (k+1) = 1

private theorem block (j : ℕ) (a : ℕ × (ℕ → ℕ)) :
    ∃ b : ℕ × (ℕ → ℕ), a.1 < b.1 ∧ (∀ k ≤ a.1, b.2 k = a.2 k) ∧
    ∀ f : ℕ → ℕ, (∀ k ≤ b.1, f k = b.2 k) → Good j f := by
  obtain ⟨g,hg,t,ht,hs⟩ := fastExt a.2 a.1 j (1/((j:ℝ)+1)) (by positivity)
  let K := max t a.1 + 1
  let v (i : ℕ) := if i < K then g i else 0
  have tK : t < K := Nat.lt_succ_of_le (le_max_left _ _)
  have aK : a.1 < K := Nat.lt_succ_of_le (le_max_right _ _)
  refine ⟨⟨K+1,v⟩,by dsimp; omega,?_,?_⟩
  · intro k hk
    change v k = a.2 k
    simpa [v,if_pos (show k < K by omega)] using hg k hk
  · intro f hf
    have eqg (i : ℕ) (hi : i ≤ t) : f i = g i := by
      rw [hf i (by change i ≤ K+1; omega)]
      exact if_pos (by omega)
    have eh : distanceMean f t = distanceMean g t := localMean t eqg t 0 (by omega)
    refine ⟨⟨t,ht,eh.symm ▸ hs⟩,K,by omega,?_,?_⟩
    · have e := hf K (by change K ≤ K+1; omega)
      change f K = v K at e
      simp [size,e,v,show K ≠ 0 by omega]
    · have e := hf (K+1) (by rfl)
      change f (K+1) = v (K+1) at e
      simp [size,e,v]

private theorem assemble : ∃ u : ℕ → ℕ, ∀ j, Good j u := by
  classical
  let next (j : ℕ) (a : ℕ × (ℕ → ℕ)) := (block j a).choose
  let seq : ℕ → ℕ × (ℕ → ℕ) := Nat.rec (0,fun _ => 0) next
  have spec (j : ℕ) := (block j (seq j)).choose_spec
  have inc (j : ℕ) : (seq j).1 < (seq (j+1)).1 := (spec j).1
  have ext (j : ℕ) (k : ℕ) (hk : k ≤ (seq j).1) :
      (seq (j+1)).2 k = (seq j).2 k := (spec j).2.1 k hk
  have mono : Monotone (fun i => (seq i).1) := (strictMono_nat_of_lt_succ inc).monotone
  have diag (k : ℕ) : k ≤ (seq k).1 := by
    induction k with
    | zero => omega
    | succ k ih => have := inc k; omega
  have stable (i n : ℕ) (hin : i ≤ n) (k : ℕ) (hk : k ≤ (seq i).1) :
      (seq n).2 k = (seq i).2 k := by
    induction n,hin using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [ext n k (hk.trans (mono hn)),ih]
  let u (k : ℕ) := (seq k).2 k
  have agree (i k : ℕ) (hk : k ≤ (seq i).1) : u k = (seq i).2 k := by
    exact (stable k (max i k) (le_max_right _ _) k (diag k)).symm.trans
      (stable i (max i k) (le_max_left _ _) k hk)
  exact ⟨u,fun j => (spec j).2.2 u (agree (j+1))⟩

end LayerWalk148448

open OMA.S_mo_148448 LayerWalk148448 in
theorem OMA.solution : type_of% @OMA.S_mo_148448.main := by
  obtain ⟨u,hu⟩ := assemble
  obtain ⟨hc,hf,hd⟩ := geometry u
  refine ⟨u,hc,hf,hd,recurrent u (fun j => (hu j).2),upper u,?_⟩
  intro ε hε N
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  let j := max n N
  have hn' : (n:ℝ) ≤ j := by exact_mod_cast le_max_left n N
  have he : 2*(1/((j:ℝ)+1)) ≤ ε := by
    rw [← mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    have := (div_lt_iff₀ hε).mp hn
    nlinarith [mul_le_mul_of_nonneg_right hn' hε.le]
  obtain ⟨t,ht,hs⟩ := (hu j).1
  exact ⟨t,(le_max_right n N).trans ht,(mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg t)).trans hs⟩

