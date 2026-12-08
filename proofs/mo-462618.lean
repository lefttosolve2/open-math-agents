import OMAStatements.S_mo_462618

namespace GlobeCount
variable {G : Type*} [Group G] (r : ℕ → Bool → G) (fs : List G) (N : ℕ)

def words : ℕ → ℕ → List G
  | 0, _ => [1]
  | n+1, m => fs.flatMap (fun g => (words n N).map (g * ·)) ++
      (List.range m).flatMap (fun i => (words n (i+1)).map (r i false * ·) ++
        (words n (i+1)).map (r i true * ·))

lemma mem_words {x : G} {n m : ℕ} : x ∈ words r fs N (n+1) m ↔
    (∃ g ∈ fs, ∃ y ∈ words r fs N n N, g * y = x) ∨
    ∃ i < m, ∃ b, ∃ y ∈ words r fs N n (i+1), r i b * y = x := by
  simp only [words, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    Bool.exists_bool]

lemma insert_row (hc : ∀ i b j c, Commute (r i b) (r j c)) {n m i : ℕ}
    {x : G} (h : x ∈ words r fs N n m) (hi : i < m) (b : Bool) :
    r i b * x ∈ words r fs N (n+1) m := by
  apply (mem_words ..).2
  right
  induction n generalizing m x with
  | zero => exact ⟨i, hi, b, x, h, rfl⟩
  | succ n ih =>
    rcases (mem_words ..).1 h with hf | ⟨j, hj, c, y, hy, rfl⟩
    · exact ⟨i, hi, b, x, (mem_words ..).2 (.inl hf), rfl⟩
    · by_cases hji : j ≤ i
      · exact ⟨i, hi, b, _, (mem_words ..).2 (.inr ⟨j, by omega, c, y, hy, rfl⟩), rfl⟩
      · refine ⟨j, hj, c, r i b * y, (mem_words ..).2 (.inr (ih hy (by omega))), ?_⟩
        rw [← mul_assoc, (hc j c i b).eq, mul_assoc]

lemma len_step (n m : ℕ) : (words r fs N (n+1) (m+1)).length =
    (words r fs N (n+1) m).length + 2 * (words r fs N n (m+1)).length := by
  simp only [words, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    List.length_append, List.length_map]
  omega

lemma len_base (n : ℕ) : (words r fs N (n+1) 0).length = fs.length * (words r fs N n N).length := by
  simp only [words, List.range_zero, List.flatMap_nil, List.append_nil]
  generalize words r fs N n N = l
  induction fs with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_mul, Nat.add_comm]

open PowerSeries OMA.S_mo_462618
lemma coeff_words (A B : ℕ) (hfs : fs.length = 2*B) (n : ℕ) :
    coeff n (traceSeries A B) = ((words r fs (A+1) n (A+1)).length : ℤ) := by
  let W (m : ℕ) : PowerSeries ℤ := mk fun k => ((words r fs (A+1) k m).length : ℤ)
  let p : PowerSeries ℤ := C (2 : ℤ) * X
  let q : PowerSeries ℤ := C (2*(B:ℤ)) * X
  let u := invOfUnit (1-p) 1
  have hu : u * (1-p) = 1 := invOfUnit_mul _ _ (by simp [p])
  have step (m : ℕ) : W (m+1) = W m + p * W (m+1) := by
    ext k
    cases k with
    | zero => simp [W,p,words]
    | succ k =>
      simp only [W, p, coeff_mk, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
      exact_mod_cast len_step r fs (A+1) k m
  have base : W 0 = 1 + q * W (A+1) := by
    ext k
    cases k with
    | zero => simp [W,q,words]
    | succ k =>
      simp only [W,q,coeff_mk, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
        coeff_one, Nat.succ_ne_zero, if_false, zero_add]
      rw [len_base, hfs]
      push_cast
      ring
  have iterate (m : ℕ) : W m = u^m * W 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h : (1-p) * W (m+1) = W m := by linear_combination step m
      calc W (m+1) = u * ((1-p)*W (m+1)) := by rw [← mul_assoc, hu, one_mul]
           _ = _ := by rw [h, ih, pow_succ]; ring
  let R := u^(A+1)
  have eqn : (1-q*R)*W 0 = 1 := by
    have h := base
    rw [iterate (A+1)] at h
    dsimp only [R]
    linear_combination h
  have hR : invOfUnit (1-q*R) 1 * (1-q*R) = 1 := invOfUnit_mul _ _ (by simp [q])
  have h0 : W 0 = invOfUnit (1-q*R) 1 := by
    calc W 0 = invOfUnit (1-q*R) 1 * ((1-q*R)*W 0) := by rw [← mul_assoc, hR, one_mul]
         _ = _ := by rw [eqn, mul_one]
  have he : W (A+1) = traceSeries A B := (iterate _).trans (congrArg (R * ·) h0)
  rw [← he]
  exact coeff_mk _ _

abbrev graph (s : Set G) := SimpleGraph.mulCayley {g : Subgroup.closure s | g.val ∈ s}

lemma conn (s : Set G) : (graph s).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨1, fun ⟨x,hx⟩ => ?_⟩
  suffices h : ∀ v : Subgroup.closure s, (graph s).Reachable v (v * ⟨x,hx⟩) by simpa using h 1
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    intro v
    by_cases h : v = v * ⟨x,Subgroup.subset_closure hx⟩
    · rw [← h]
    · apply SimpleGraph.Adj.reachable
      apply (SimpleGraph.mulCayley_adj' ..).2
      exact ⟨h, ⟨x,Subgroup.subset_closure hx⟩, hx, Or.inl rfl⟩
  | one => intro v; change (graph s).Reachable v (v * 1); simp
  | mul x y hx hy ihx ihy =>
    intro v
    simpa [mul_assoc] using (ihx v).trans (ihy (v * ⟨x,hx⟩))
  | inv x hx ih =>
    intro v
    change (graph s).Reachable v (v * (⟨x,hx⟩ : Subgroup.closure s)⁻¹)
    simpa using (ih (v * (⟨x,hx⟩ : Subgroup.closure s)⁻¹)).symm

def Letter (x : G) := x ∈ fs ∨ ∃ i < N, ∃ b, r i b = x

lemma count_bound [Finite G] (K : SimpleGraph G) (hc : ∀ i b j c, Commute (r i b) (r j c))
    (hK : K.Connected) (hs : ∀ x y, K.Adj x y → Letter r fs N (x⁻¹*y)) :
    Nat.card G ≤ ∑ k ∈ Finset.range (K.diam+1), (words r fs N k N).length := by
  classical
  let _ := Fintype.ofFinite G
  have hw {x y : G} (w : K.Walk x y) : x⁻¹*y ∈ words r fs N w.length N := by
    induction w with
    | nil => simp [words]
    | @cons x z y h w ih =>
      rw [SimpleGraph.Walk.length_cons, show x⁻¹*y = (x⁻¹*z)*(z⁻¹*y) by group]
      rcases hs x z h with hf | ⟨i,hi,b,hb⟩
      · exact (mem_words ..).2 (.inl ⟨_, hf, _, ih, rfl⟩)
      · rw [← hb]
        exact insert_row r fs N hc ih hi b
  let U := Finset.range (K.diam+1)
  let F (k : ℕ) := (words r fs N k N).toFinset
  have hall : Finset.univ ⊆ U.biUnion F := by
    intro g _
    obtain ⟨w,hwlen⟩ := hK.exists_walk_length_eq_dist 1 g
    refine Finset.mem_biUnion.2 ⟨w.length, ?_, ?_⟩
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le (hwlen ▸ K.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hK)))
    · simpa [F] using hw w
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact (Finset.card_le_card hall).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun k _ => List.toFinset_card_le _)))

lemma rotate_eq (A B : ℕ) (i j : Fin (A+1)) (c : Fin (2*B)) :
    rotate A B i (j,c) = if i=j then (j,finRotate (2*B) c) else (j,c) := by
  split_ifs with h
  · subst j
    exact Equiv.Perm.viaFintypeEmbedding_apply_image _ _ c
  · apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨x, hx⟩
    exact h (congrArg Prod.fst hx)

lemma rotate_comm (A B : ℕ) (i j : Fin (A+1)) : Commute (rotate A B i) (rotate A B j) := by
  by_cases h : i=j
  · subst j; exact Commute.refl _
  ext ⟨a,c⟩ : 1
  simp only [Equiv.Perm.mul_apply,rotate_eq]
  split_ifs <;> simp_all [rotate_eq]

def row (A B : ℕ) (i : Fin (A+1)) : globe A B :=
  ⟨rotate A B i, Subgroup.subset_closure (.inl ⟨i,rfl⟩)⟩
def wrap (A i : ℕ) : Fin (A+1) := ⟨i % (A+1), Nat.mod_lt _ (by omega)⟩
def rows (A B : ℕ) (i : ℕ) (b : Bool) : globe A B :=
  if b then (row A B (wrap A i))⁻¹ else row A B (wrap A i)
def flips (A B : ℕ) : List (globe A B) := List.ofFn fun j : Fin (2*B) =>
  ⟨flip A B j, Subgroup.subset_closure (.inr ⟨j,rfl⟩)⟩

lemma rows_comm (A B : ℕ) (i : ℕ) (b : Bool) (j : ℕ) (c : Bool) :
    Commute (rows A B i b) (rows A B j c) := by
  have h : Commute (row A B (wrap A i)) (row A B (wrap A j)) := Subtype.ext (rotate_comm A B _ _).eq
  cases b <;> cases c
  exacts [h, h.inv_right, h.inv_left, h.inv_left.inv_right]

lemma letters (A B : ℕ) (g : globe A B) (h : g.val ∈ moves A B) :
    Letter (rows A B) (flips A B) (A+1) g ∧ Letter (rows A B) (flips A B) (A+1) g⁻¹ := by
  rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
  · have e : row A B i = g := Subtype.ext hi
    subst g
    have e : wrap A i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    constructor
    · right; exact ⟨i.val, i.isLt, false, by simp [rows,e]⟩
    · right; exact ⟨i.val, i.isLt, true, by simp [rows,e]⟩
  · have mem : g ∈ flips A B := List.mem_ofFn.2 ⟨j,Subtype.ext hj⟩
    have eq : g⁻¹ = g := by
      apply Subtype.ext
      change (g.val)⁻¹ = g.val
      rw [← hj]
      rfl
    exact ⟨.inl mem, eq ▸ Or.inl mem⟩

end GlobeCount

open GlobeCount OMA.S_mo_462618

theorem OMA.solution : type_of% @OMA.S_mo_462618.main := by
  intro A B _ _
  apply Nat.sInf_le
  change (Nat.card (globe A B) : ℤ) ≤ ∑ k ∈ Finset.range (diameter A B + 1), PowerSeries.coeff k (traceSeries A B)
  let K := graph (moves A B)
  have h := count_bound (rows A B) (flips A B) (A+1) K (rows_comm A B) (conn _) (by
    intro x y hxy
    rcases ((SimpleGraph.mulCayley_adj _ _ _).1 hxy).2 with h | h
    · exact (letters A B _ h).1
    · simpa using (letters A B _ h).2)
  simp_rw [coeff_words (rows A B) (flips A B) A B (by simp [flips])]
  exact_mod_cast h