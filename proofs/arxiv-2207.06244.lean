import OMAStatements.S_arxiv_2207_06244

namespace OMA.P_arxiv_2207_06244

open OMA.S_arxiv_2207_06244 SimpleGraph
open scoped Sym2

theorem solution : type_of% @OMA.S_arxiv_2207_06244.main := by
  intro V G sign
  have hz_sq : ∀ z : ℤˣ, z * z = 1 := fun z => by
    rcases Int.units_eq_one_or z with rfl | rfl <;> decide
  have hwalk_append : ∀ {u v w : V} (p : G.Walk u v) (q : G.Walk v w),
      walkSign sign (p.append q) = walkSign sign p * walkSign sign q := by
    intro u v w p q
    simp [walkSign]
  have hwalk_rev : ∀ {u v : V} (p : G.Walk u v), walkSign sign p.reverse = walkSign sign p := by
    intro u v p
    induction p with
    | nil => simp [walkSign]
    | @cons a b c hab q ih =>
      rw [Walk.reverse_cons, hwalk_append, ih, mul_comm]
      simp [walkSign, Sym2.eq_swap]
  constructor
  · intro hcyc
    -- First show every closed walk has walkSign = 1 by strong induction on length!
    have hclosed : ∀ n : ℕ, ∀ (v : V) (p : G.Walk v v), p.length = n → walkSign sign p = 1 := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro v p hlen
        classical
        cases p with
        | nil => simp [walkSign]
        | @cons _ w _ hvw q =>
          by_cases hq_path : q.IsPath
          · -- q is a path from w to v!
            cases q with
            | nil => exact (hvw.ne rfl).elim
            | @cons _ u _ hwu q' =>
              cases q' with
              | nil =>
                -- 2-cycle v - w - v!
                simp only [walkSign, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, mul_one, Sym2.eq_swap]
                exact hz_sq (sign s(v, w))
              | @cons _ x _ hux q'' =>
                -- Length ≥ 3 and q = cons hwu (cons hux q'') is a path from w to v:
                -- so cons hvw q is a cycle!
                have hcycle : (Walk.cons hvw (Walk.cons hwu (Walk.cons hux q''))).IsCycle := by
                  rw [Walk.cons_isCycle_iff]
                  refine ⟨hq_path, ?_⟩
                  intro hmem
                  -- Since q is a path, its first edge is s(w, u) and w ∉ (cons hux q'').support!
                  have hw_not_in : w ∉ (Walk.cons hux q'').support :=
                    (Walk.cons_isPath_iff hwu (Walk.cons hux q'')).mp hq_path |>.2
                  have hu_not_in : u ∉ q''.support :=
                    (Walk.cons_isPath_iff hux q'').mp hq_path.of_cons |>.2
                  simp only [Walk.edges_cons, List.mem_cons] at hmem
                  rcases hmem with heq | hmem'
                  · have hcases := Sym2.eq_iff.mp heq
                    rcases hcases with ⟨rfl, _⟩ | ⟨hvu, _⟩
                    · exact hvw.ne rfl
                    · subst hvu
                      exact hu_not_in (Walk.end_mem_support q'')
                  · have hmem'' : s(v, w) ∈ (Walk.cons hux q'').edges := by
                      simpa only [Walk.edges_cons, List.mem_cons] using hmem'
                    exact hw_not_in (Walk.snd_mem_support_of_mem_edges (Walk.cons hux q'') hmem'')
                exact hcyc v _ hcycle
          · -- q is NOT a path, so q contains a shorter nontrivial closed subwalk!
            have hsplit : ∀ {a b : V} (r : G.Walk a b), ¬ r.IsPath →
                ∃ (x : V) (r1 : G.Walk a x) (r2 : G.Walk x x) (r3 : G.Walk x b),
                  0 < r2.length ∧ r1.length + r2.length + r3.length = r.length ∧
                  walkSign sign r = walkSign sign r1 * walkSign sign r2 * walkSign sign r3 := by
              intro a b r
              induction r with
              | nil => intro h; exact (h Walk.IsPath.nil).elim
              | @cons a c b hac r' ihr =>
                intro hnot
                by_cases ha_mem : a ∈ r'.support
                · let r2 : G.Walk a a := Walk.cons hac (r'.takeUntil a ha_mem)
                  let r3 : G.Walk a b := r'.dropUntil a ha_mem
                  have hspec : (r'.takeUntil a ha_mem).append r3 = r' :=
                    Walk.take_spec r' ha_mem
                  refine ⟨a, Walk.nil, r2, r3, by simp [r2], ?_, ?_⟩
                  · have hlen_sp := congrArg Walk.length hspec
                    rw [Walk.length_append] at hlen_sp
                    simp [r2]
                    omega
                  · have hfull : r2.append r3 = Walk.cons hac r' := by
                      change Walk.cons hac ((r'.takeUntil a ha_mem).append r3) = Walk.cons hac r'
                      rw [hspec]
                    rw [← hfull, hwalk_append]
                    simp [walkSign]
                · have hr'_not : ¬ r'.IsPath := fun hp =>
                    hnot ((Walk.cons_isPath_iff hac r').mpr ⟨hp, ha_mem⟩)
                  obtain ⟨x, r1, r2, r3, hpos, hlen_r, hsign_r⟩ := ihr hr'_not
                  refine ⟨x, Walk.cons hac r1, r2, r3, hpos, ?_, ?_⟩
                  · simp only [Walk.length_cons]
                    omega
                  · simp only [walkSign, Walk.edges_cons, List.map_cons, List.prod_cons]
                    change sign s(a, c) * walkSign sign r' =
                      (sign s(a, c) * walkSign sign r1) * walkSign sign r2 * walkSign sign r3
                    rw [hsign_r]
                    ac_rfl
            obtain ⟨x, q1, q2, q3, hq2_pos, hq_len, hq_sign⟩ := hsplit q hq_path
            have hq2_lt : q2.length < n := by
              simp only [Walk.length_cons] at hlen
              omega
            have hshort : (Walk.cons hvw (q1.append q3)).length < n := by
              simp only [Walk.length_cons, Walk.length_append] at hlen ⊢
              omega
            have h1 := ih q2.length hq2_lt x q2 rfl
            have h2 := ih _ hshort v (Walk.cons hvw (q1.append q3)) rfl
            have hws : walkSign sign (Walk.cons hvw q) =
                walkSign sign (Walk.cons hvw (q1.append q3)) * walkSign sign q2 := by
              change sign s(v, w) * walkSign sign q =
                (sign s(v, w) * walkSign sign (q1.append q3)) * walkSign sign q2
              rw [hq_sign, hwalk_append]
              ac_rfl
            rw [hws, h1, h2, mul_one]
    -- Define label v using a chosen basepoint in each connected component!
    classical
    let rep : V → V := fun v => (G.connectedComponentMk v).out
    have hreach : ∀ v : V, G.Reachable (rep v) v := fun v => by
      have hmk : G.connectedComponentMk (rep v) = G.connectedComponentMk v :=
        Quot.out_eq (G.connectedComponentMk v)
      exact ConnectedComponent.exact hmk
    let baseWalk : ∀ v : V, G.Walk (rep v) v := fun v => (hreach v).some
    let label : V → ℤˣ := fun v => walkSign sign (baseWalk v)
    refine ⟨label, fun u v huv => ?_⟩
    have hrep_eq : rep u = rep v := by
      dsimp only [rep]
      rw [ConnectedComponent.sound huv.reachable]
    let w_v : G.Walk (rep u) v := (baseWalk v).copy hrep_eq.symm rfl
    have hw_v_sign : walkSign sign w_v = label v := by
      simp [w_v, label, walkSign]
    let loop : G.Walk (rep u) (rep u) :=
      (baseWalk u).append (Walk.cons huv w_v.reverse)
    have hloop1 : walkSign sign loop = 1 := hclosed loop.length (rep u) loop rfl
    have hloop_eq : walkSign sign loop = label u * sign s(u, v) * label v := by
      rw [show loop = (baseWalk u).append (Walk.cons huv w_v.reverse) from rfl, hwalk_append]
      change label u * (sign s(u, v) * walkSign sign w_v.reverse) = label u * sign s(u, v) * label v
      rw [hwalk_rev, hw_v_sign, mul_assoc]
    rw [hloop_eq] at hloop1
    calc sign s(u, v)
        = (label u * label u) * sign s(u, v) * (label v * label v) := by
          rw [hz_sq, hz_sq, one_mul, mul_one]
      _ = label u * (label u * sign s(u, v) * label v) * label v := by ac_rfl
      _ = label u * 1 * label v := by rw [hloop1]
      _ = label u * label v := by rw [mul_one]
  · rintro ⟨label, hlabel⟩ v c _
    have hwalk : ∀ {a b : V} (p : G.Walk a b), walkSign sign p = label a * label b := by
      intro a b p
      induction p with
      | nil =>
        simp only [walkSign, Walk.edges_nil, List.map_nil, List.prod_nil]
        exact (hz_sq _).symm
      | @cons a b d hab q ih =>
        simp only [walkSign, Walk.edges_cons, List.map_cons, List.prod_cons]
        change sign s(a, b) * walkSign sign q = label a * label d
        rw [hlabel a b hab, ih]
        calc (label a * label b) * (label b * label d)
            = label a * (label b * label b) * label d := by ac_rfl
          _ = label a * 1 * label d := by rw [hz_sq]
          _ = label a * label d := by rw [mul_one]
    rw [hwalk c, hz_sq]

end OMA.P_arxiv_2207_06244

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06244.main :=
  OMA.P_arxiv_2207_06244.solution
