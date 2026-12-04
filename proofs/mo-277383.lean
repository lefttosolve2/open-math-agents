import OMAStatements.S_mo_277383

open OMA.S_mo_277383

private def remA : Fin 4 → Fin 4 := ![2, 0, 0, 1]
private def remB : Fin 4 → Fin 4 := ![3, 3, 1, 2]

private theorem cover (e i : Fin 4) :
    i = tail e ∨ i = head e ∨ i = remA e ∨ i = remB e := by revert e i; decide

private theorem tail_lt_head (e : Fin 4) : tail e < head e := by revert e; decide

private noncomputable def support {n m : ℕ} (paths : Fin n → (Fin m ↪ Fin n))
    (u v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p => precedes (paths p) u v)

private theorem in_support {n m : ℕ} {paths : Fin n → (Fin m ↪ Fin n)}
    {u v p : Fin n} : p ∈ support paths u v ↔ precedes (paths p) u v := by
  classical
  simp [support]

private theorem sparse_arc {n m : ℕ} {paths : Fin n → (Fin m ↪ Fin n)}
    (hfree : ¬ hasD paths) (v : Fin 4 ↪ Fin n) :
    ∃ e, (support paths (v (tail e)) (v (head e))).card ≤ 3 := by
  classical
  by_contra! h
  let S := fun e => support paths (v (tail e)) (v (head e))
  have choose (e : Fin 4) (used : Finset (Fin n)) (hu : used.card ≤ 3) :
      ∃ p ∈ S e, p ∉ used :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hu (h e))
  obtain ⟨p₀, h₀, _⟩ := choose 0 ∅ (by simp)
  obtain ⟨p₁, h₁, h10⟩ := choose 1 {p₀} (by simp)
  obtain ⟨p₂, h₂, h210⟩ := choose 2 {p₀, p₁}
    (Finset.card_le_two.trans (by decide))
  obtain ⟨p₃, h₃, h3210⟩ := choose 3 {p₀, p₁, p₂} Finset.card_le_three
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h10 h210 h3210
  let p : Fin 4 ↪ Fin n := ⟨![p₀, p₁, p₂, p₃], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  apply hfree
  refine ⟨v, p, fun e => in_support.mp ?_⟩
  change p e ∈ S e
  fin_cases e
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem OMA.solution : type_of% @OMA.S_mo_277383.main := by
  classical
  intro n m hn paths hfree
  let k := m / 4
  have hk : 4 * k ≤ m := by omega
  let pos (i : Fin 4) (t : Fin k) : Fin m := (finProdFinEquiv (i, t)).castLE hk
  have pos_inj {i j : Fin 4} {s t : Fin k} (h : pos i s = pos j t) :
      i = j ∧ s = t := by
    have h' : finProdFinEquiv (i, s) = finProdFinEquiv (j, t) :=
      Fin.eq_of_val_eq (congrArg (fun a : Fin m => a.val) h)
    exact Prod.mk.inj (finProdFinEquiv.injective h')
  have pos_lt {i j : Fin 4} (h : i < j) (s t : Fin k) : pos i s < pos j t := by
    change s.val + k * i.val < t.val + k * j.val
    have hij : i.val + 1 ≤ j.val := h
    calc
      s.val + k * i.val < k * (i.val + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ k * j.val := Nat.mul_le_mul_left _ hij
      _ ≤ t.val + k * j.val := Nat.le_add_left _ _
  let Chart := Fin n × (Fin 4 → Fin k)
  let vertices (X : Chart) : Fin 4 ↪ Fin n :=
    ⟨fun i => paths X.1 (pos i (X.2 i)),
      fun i j h => (pos_inj ((paths X.1).injective h)).1⟩
  let arc (X : Chart) : Fin 4 := Classical.choose (sparse_arc hfree (vertices X))
  have h_arc (X : Chart) :
      (support paths (vertices X (tail (arc X))) (vertices X (head (arc X)))).card ≤ 3 :=
    Classical.choose_spec (sparse_arc hfree (vertices X))
  let uv (X : Chart) : Fin n × Fin n :=
    (vertices X (tail (arc X)), vertices X (head (arc X)))
  have in_uv (X : Chart) : X.1 ∈ support paths (uv X).1 (uv X).2 :=
    in_support.mpr
      ⟨pos _ _, pos _ _, pos_lt (tail_lt_head (arc X)) _ _, rfl, rfl⟩
  have rank_exists (a : Fin n × Fin n) (ha : (support paths a.1 a.2).card ≤ 3) :
      Nonempty ((support paths a.1 a.2) ↪ Fin 3) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using ha
  let rank (a : Fin n × Fin n) (ha : (support paths a.1 a.2).card ≤ 3) :=
    Classical.choice (rank_exists a ha)
  have rank_inj {u v : Fin n × Fin n} (huv : u = v)
      {hu : (support paths u.1 u.2).card ≤ 3} {hv : (support paths v.1 v.2).card ≤ 3}
      {p : support paths u.1 u.2} {q : support paths v.1 v.2}
      (h : rank u hu p = rank v hv q) : p.val = q.val := by
    subst v
    exact congrArg Subtype.val ((rank u hu).injective h)
  let encode (X : Chart) : (Fin n × Fin n) × Fin 3 × Fin 4 × Fin k × Fin k :=
    (uv X, rank (uv X) (h_arc X) ⟨X.1, in_uv X⟩, arc X,
      X.2 (remA (arc X)), X.2 (remB (arc X)))
  have hinj : Function.Injective encode := by
    intro X Y h
    have hu : uv X = uv Y := congrArg Prod.fst h
    have hrank := congrArg (fun a => a.2.1) h
    change rank (uv X) (h_arc X) ⟨X.1, in_uv X⟩ =
      rank (uv Y) (h_arc Y) ⟨Y.1, in_uv Y⟩ at hrank
    have hp : X.1 = Y.1 := rank_inj hu (hu := h_arc X) (hv := h_arc Y) hrank
    have he : arc X = arc Y := congrArg (fun a => a.2.2.1) h
    have ha : X.2 (remA (arc X)) = Y.2 (remA (arc Y)) :=
      congrArg (fun a => a.2.2.2.1) h
    have hb : X.2 (remB (arc X)) = Y.2 (remB (arc Y)) :=
      congrArg (fun a => a.2.2.2.2) h
    refine Prod.ext hp (funext fun i => ?_)
    rcases cover (arc X) i with hi | hi | hi | hi
    · have hv := congrArg Prod.fst hu
      change paths X.1 (pos (tail (arc X)) (X.2 (tail (arc X)))) =
        paths Y.1 (pos (tail (arc Y)) (Y.2 (tail (arc Y)))) at hv
      rw [← hp, ← he] at hv
      simpa [hi] using (pos_inj ((paths X.1).injective hv)).2
    · have hv := congrArg Prod.snd hu
      change paths X.1 (pos (head (arc X)) (X.2 (head (arc X)))) =
        paths Y.1 (pos (head (arc Y)) (Y.2 (head (arc Y)))) at hv
      rw [← hp, ← he] at hv
      simpa [hi] using (pos_inj ((paths X.1).injective hv)).2
    · simpa [hi, ← he] using ha
    · simpa [hi, ← he] using hb
  have hcount := Fintype.card_le_of_injective encode hinj
  have hcount' : n * k^4 ≤ (n*n) * (3 * (4 * (k*k))) := by
    simpa [Chart] using hcount
  change k^2 ≤ 12 * n
  by_cases hzero : k = 0
  · simp [hzero]
  have hpos : 0 < n * k^2 := Nat.mul_pos hn (pow_pos (Nat.pos_of_ne_zero hzero) _)
  apply Nat.le_of_mul_le_mul_left (c := n * k^2) _ hpos
  calc
    n * k^2 * k^2 = n * k^4 := by ring
    _ ≤ (n*n) * (3 * (4 * (k*k))) := hcount'
    _ = n * k^2 * (12*n) := by ring
