import OMAStatements.S_mo_284442

-- Problem: Intersection of cone types
-- Upstream: formal-conjectures statements/mo-284442.lean:0 (declaration OMA.S_mo_284442.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_284442

namespace MO284442

private def stepWord (a d : Bool) : List (Bool × Bool) → List (Bool × Bool)
  | [] => [(a, d)]
  | hd :: tl => if a = hd.1 ∧ d = !hd.2 then tl else (a, d) :: hd :: tl

private lemma reduce_cons_eq (a d : Bool) (L : List (Bool × Bool)) :
    FreeGroup.reduce ((a, d) :: L) = stepWord a d (FreeGroup.reduce L) := by
  change (List.casesOn (FreeGroup.reduce L) [(a, d)]
    (fun hd tl => if a = hd.1 ∧ d = !hd.2 then tl else (a, d) :: hd :: tl)) =
    stepWord a d (FreeGroup.reduce L)
  cases FreeGroup.reduce L <;> rfl

open scoped Classical

private abbrev F2 := FreeGroup Bool
private abbrev G0 := F2 × ℤˣ

private def genA : F2 := FreeGroup.of false
private def genB : F2 := FreeGroup.of true

private noncomputable def S0 : Finset G0 :=
  {(genA, 1), (genA⁻¹, 1), (genB, 1), (genB⁻¹, 1), (genB, -1), (genB⁻¹, -1)}

private lemma S0_symm : ∀ s ∈ S0, s⁻¹ ∈ S0 := by
  intro s hs
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · right; left; ext <;> simp
  · left; ext <;> simp
  · right; right; right; left; ext <;> simp
  · right; right; left; ext <;> simp
  · right; right; right; right; right
    ext
    · rfl
    · simp
  · right; right; right; right; left
    ext
    · simp
    · simp

private lemma S0_ne_one {s : G0} (hs : s ∈ S0) : s ≠ 1 := by
  intro h
  have h1 : s.1 = 1 := congrArg Prod.fst h
  have hlen : s.1.toWord.length = 0 := by rw [h1, FreeGroup.toWord_one]; rfl
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [genA, genB, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at hlen

private lemma mem_closure_fst (w : F2) :
    ((w, 1) : G0) ∈ Subgroup.closure (S0 : Set G0) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact Subgroup.one_mem _
  | of x =>
    cases x
    · exact Subgroup.subset_closure (by simp [S0, genA])
    · exact Subgroup.subset_closure (by simp [S0, genB])
  | inv_of x =>
    cases x
    · exact Subgroup.subset_closure (by simp [S0, genA])
    · exact Subgroup.subset_closure (by simp [S0, genB])
  | mul x y hx hy =>
    have hm : ((x, 1) : G0) * (y, 1) = (x * y, 1) := by ext <;> simp
    rw [← hm]
    exact Subgroup.mul_mem _ hx hy

private lemma closure_S0_eq_top : Subgroup.closure (S0 : Set G0) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rcases g with ⟨w, c⟩
  have hneg : ((1 : F2), (-1 : ℤˣ)) ∈ Subgroup.closure (S0 : Set G0) := by
    have h1 : (genB, (1 : ℤˣ)) ∈ Subgroup.closure (S0 : Set G0) :=
      Subgroup.subset_closure (by simp [S0])
    have h2 : (genB⁻¹, (-1 : ℤˣ)) ∈ Subgroup.closure (S0 : Set G0) :=
      Subgroup.subset_closure (by simp [S0])
    have hm : (genB, (1 : ℤˣ)) * (genB⁻¹, (-1 : ℤˣ)) = ((1 : F2), (-1 : ℤˣ)) := by
      ext <;> simp
    rw [← hm]
    exact Subgroup.mul_mem _ h1 h2
  rcases Int.units_eq_one_or c with rfl | rfl
  · exact mem_closure_fst w
  · have hm : ((w, 1) : G0) * (1, -1) = (w, -1) := by ext <;> simp
    rw [← hm]
    exact Subgroup.mul_mem _ (mem_closure_fst w) hneg

private def hasB (w : F2) : Prop :=
  ∃ p ∈ w.toWord, p.1 = true

private noncomputable def phi (g : G0) : ℕ :=
  if g.2 = 1 ∨ hasB g.1 then g.1.toWord.length else g.1.toWord.length + 2

private lemma hasB_inv (w : F2) : hasB w⁻¹ ↔ hasB w := by
  simp only [hasB, FreeGroup.toWord_inv, FreeGroup.invRev, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, hp⟩
    exact ⟨q, hq, hp⟩
  · rintro ⟨q, hq, hqt⟩
    exact ⟨(q.1, !q.2), ⟨q, hq, rfl⟩, hqt⟩

private lemma len_inv (w : F2) : w⁻¹.toWord.length = w.toWord.length := by
  simp [FreeGroup.toWord_inv, FreeGroup.invRev]

private lemma phi_inv (g : G0) : phi g⁻¹ = phi g := by
  rcases g with ⟨w, c⟩
  have h1 : (c⁻¹ = (1 : ℤˣ)) ↔ (c = (1 : ℤˣ)) := inv_eq_one
  simp only [phi, Prod.inv_mk, hasB_inv, len_inv, h1]

private lemma phi_one : phi (1 : G0) = 0 := by
  simp [phi, FreeGroup.toWord_one]

private lemma len_le_phi (g : G0) : g.1.toWord.length ≤ phi g := by
  unfold phi
  split_ifs <;> omega

private lemma phi_le_len_add_two (g : G0) : phi g ≤ g.1.toWord.length + 2 := by
  unfold phi
  split_ifs <;> omega

private lemma reduce_cons_of_reduced (a d : Bool) (L : List (Bool × Bool))
    (hL : FreeGroup.IsReduced L) :
    FreeGroup.reduce ((a, d) :: L) = stepWord a d L := by
  rw [reduce_cons_eq, FreeGroup.isReduced_iff_reduce_eq.mp hL]

private lemma toWord_step_mul (a d : Bool) (w : F2) :
    (FreeGroup.mk [(a, d)] * w).toWord = stepWord a d w.toWord := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk]
  have hred1 : FreeGroup.reduce [(a, d)] = [(a, d)] := rfl
  rw [hred1, List.singleton_append]
  exact reduce_cons_of_reduced a d w.toWord FreeGroup.isReduced_toWord

private lemma phi_mul_left_a (d : Bool) (g : G0) :
    phi ((FreeGroup.mk [(false, d)], (1 : ℤˣ)) * g) ≤ phi g + 1 := by
  rcases g with ⟨w, c⟩
  have htw := toWord_step_mul false d w
  change phi (FreeGroup.mk [(false, d)] * w, 1 * c) ≤ phi (w, c) + 1
  rw [one_mul]
  cases hw : w.toWord with
  | nil =>
    rw [hw] at htw
    dsimp only [stepWord] at htw
    have hnb1 : ¬ hasB (FreeGroup.mk [(false, d)] * w) := by
      simp [hasB, htw]
    have hnb2 : ¬ hasB w := by simp [hasB, hw]
    unfold phi
    simp only [hnb1, hnb2, or_false, htw, hw, List.length_singleton, List.length_nil]
    split_ifs <;> omega
  | cons hd tl =>
    rw [hw] at htw
    dsimp only [stepWord] at htw
    by_cases hcan : false = hd.1 ∧ d = !hd.2
    · rw [if_pos hcan] at htw
      have hB : hasB (FreeGroup.mk [(false, d)] * w) ↔ hasB w := by
        simp only [hasB, htw, hw, List.mem_cons]
        constructor
        · rintro ⟨p, hp, hpt⟩; exact ⟨p, Or.inr hp, hpt⟩
        · rintro ⟨p, rfl | hp, hpt⟩
          · exact absurd hpt (by simp [← hcan.1])
          · exact ⟨p, hp, hpt⟩
      unfold phi
      simp only [hB, htw, hw, List.length_cons]
      split_ifs <;> omega
    · rw [if_neg hcan] at htw
      have hB : hasB (FreeGroup.mk [(false, d)] * w) ↔ hasB w := by
        simp only [hasB, htw, hw, List.mem_cons]
        constructor
        · rintro ⟨p, rfl | hp, hpt⟩
          · exact absurd hpt (by simp)
          · exact ⟨p, hp, hpt⟩
        · rintro ⟨p, hp, hpt⟩
          exact ⟨p, Or.inr hp, hpt⟩
      unfold phi
      simp only [hB, htw, hw, List.length_cons]
      split_ifs <;> omega

private lemma phi_mul_left_b (d : Bool) (ε : ℤˣ) (g : G0) :
    phi ((FreeGroup.mk [(true, d)], ε) * g) ≤ phi g + 1 := by
  rcases g with ⟨w, c⟩
  have htw := toWord_step_mul true d w
  change phi (FreeGroup.mk [(true, d)] * w, ε * c) ≤ phi (w, c) + 1
  cases hw : w.toWord with
  | nil =>
    rw [hw] at htw
    dsimp only [stepWord] at htw
    have hB : hasB (FreeGroup.mk [(true, d)] * w) := ⟨(true, d), by simp [htw], rfl⟩
    have hphi1 : phi (FreeGroup.mk [(true, d)] * w, ε * c) = 1 := by
      simp [phi, hB, htw]
    omega
  | cons hd tl =>
    rw [hw] at htw
    dsimp only [stepWord] at htw
    have hge : tl.length + 1 ≤ phi (w, c) := by
      have := len_le_phi (w, c)
      rw [hw, List.length_cons] at this
      exact this
    by_cases hcan : true = hd.1 ∧ d = !hd.2
    · rw [if_pos hcan] at htw
      have hle : phi (FreeGroup.mk [(true, d)] * w, ε * c) ≤ tl.length + 2 := by
        have := phi_le_len_add_two (FreeGroup.mk [(true, d)] * w, ε * c)
        rw [htw] at this
        exact this
      omega
    · rw [if_neg hcan] at htw
      have hB : hasB (FreeGroup.mk [(true, d)] * w) := ⟨(true, d), by simp [htw], rfl⟩
      have hphi1 : phi (FreeGroup.mk [(true, d)] * w, ε * c) = tl.length + 2 := by
        simp [phi, hB, htw]
      omega

private lemma genA_eq : genA = FreeGroup.mk [(false, true)] := rfl
private lemma genA_inv_eq : genA⁻¹ = FreeGroup.mk [(false, false)] := by
  apply FreeGroup.toWord_injective
  simp [genA, FreeGroup.toWord_inv, FreeGroup.toWord_of, FreeGroup.invRev, FreeGroup.toWord_mk,
    FreeGroup.reduce]

private lemma genB_eq : genB = FreeGroup.mk [(true, true)] := rfl
private lemma genB_inv_eq : genB⁻¹ = FreeGroup.mk [(true, false)] := by
  apply FreeGroup.toWord_injective
  simp [genB, FreeGroup.toWord_inv, FreeGroup.toWord_of, FreeGroup.invRev, FreeGroup.toWord_mk,
    FreeGroup.reduce]

private lemma phi_mul_left_le (s g : G0) (hs : s ∈ S0) : phi (s * g) ≤ phi g + 1 := by
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [genA_eq]; exact phi_mul_left_a true g
  · rw [genA_inv_eq]; exact phi_mul_left_a false g
  · rw [genB_eq]; exact phi_mul_left_b true 1 g
  · rw [genB_inv_eq]; exact phi_mul_left_b false 1 g
  · rw [genB_eq]; exact phi_mul_left_b true (-1) g
  · rw [genB_inv_eq]; exact phi_mul_left_b false (-1) g

private lemma phi_mul_right_le (g s : G0) (hs : s ∈ S0) : phi (g * s) ≤ phi g + 1 := by
  rw [← phi_inv (g * s), mul_inv_rev, ← phi_inv g]
  exact phi_mul_left_le s⁻¹ g⁻¹ (S0_symm s hs)

private lemma phi_adj_le {u v : G0} (h : (cayleyGraph S0).Adj u v) : phi v ≤ phi u + 1 := by
  have hs : u⁻¹ * v ∈ S0 := by
    rcases h.2 with h1 | h2
    · exact h1
    · have := S0_symm (v⁻¹ * u) h2
      simpa [mul_inv_rev] using this
  have hv : u * (u⁻¹ * v) = v := mul_inv_cancel_left u v
  rw [← hv]
  exact phi_mul_right_le u (u⁻¹ * v) hs

private lemma phi_le_walk_length {u v : G0} (p : (cayleyGraph S0).Walk u v) :
    phi v ≤ phi u + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have hstep := phi_adj_le hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma adj_left_mul (x : G0) {u v : G0} (h : (cayleyGraph S0).Adj u v) :
    (cayleyGraph S0).Adj (x * u) (x * v) := by
  refine ⟨fun heq => h.1 (mul_left_cancel heq), ?_⟩
  rcases h.2 with h1 | h2
  · left; simpa [mul_inv_rev, mul_assoc] using h1
  · right; simpa [mul_inv_rev, mul_assoc] using h2

private def leftMulWalk (x : G0) :
    ∀ {u v : G0}, (cayleyGraph S0).Walk u v → (cayleyGraph S0).Walk (x * u) (x * v)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (adj_left_mul x h) (leftMulWalk x p)

private lemma length_leftMulWalk (x : G0) {u v : G0} (p : (cayleyGraph S0).Walk u v) :
    (leftMulWalk x p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [leftMulWalk, ih]

private lemma adj_one_step (p : Bool × Bool) :
    (cayleyGraph S0).Adj (1 : G0) (FreeGroup.mk [p], (1 : ℤˣ)) := by
  have hmem : (FreeGroup.mk [p], (1 : ℤˣ)) ∈ S0 := by
    rcases p with ⟨a, d⟩
    cases a <;> cases d
    · rw [← genA_inv_eq]; simp [S0]
    · rw [← genA_eq]; simp [S0]
    · rw [← genB_inv_eq]; simp [S0]
    · rw [← genB_eq]; simp [S0]
  refine ⟨(S0_ne_one hmem).symm, Or.inl (by simpa using hmem)⟩

private lemma adj_one_step_neg (d : Bool) :
    (cayleyGraph S0).Adj (1 : G0) (FreeGroup.mk [(true, d)], (-1 : ℤˣ)) := by
  have hmem : (FreeGroup.mk [(true, d)], (-1 : ℤˣ)) ∈ S0 := by
    cases d
    · rw [← genB_inv_eq]; simp [S0]
    · rw [← genB_eq]; simp [S0]
  refine ⟨(S0_ne_one hmem).symm, Or.inl (by simpa using hmem)⟩

private lemma exists_walk_list_one (L : List (Bool × Bool)) :
    ∃ p : (cayleyGraph S0).Walk (1 : G0) (FreeGroup.mk L, 1), p.length = L.length := by
  induction L with
  | nil => exact ⟨.nil, rfl⟩
  | cons a L ih =>
    obtain ⟨q, hq⟩ := ih
    let s : G0 := (FreeGroup.mk [a], 1)
    have hmul : s * (FreeGroup.mk L, 1) = (FreeGroup.mk (a :: L), 1) := by
      ext
      · change FreeGroup.mk [a] * FreeGroup.mk L = FreeGroup.mk (a :: L)
        rfl
      · simp [s]
    let hq' := (leftMulWalk s q).copy (mul_one s) hmul
    refine ⟨.cons (adj_one_step a) hq', ?_⟩
    simp [hq', length_leftMulWalk, hq]

private lemma exists_walk_list_neg (L : List (Bool × Bool)) (hB : ∃ x ∈ L, x.1 = true) :
    ∃ p : (cayleyGraph S0).Walk (1 : G0) (FreeGroup.mk L, -1), p.length = L.length := by
  induction L with
  | nil =>
    rcases hB with ⟨_, hx, _⟩
    exact absurd hx (by simp)
  | cons a L ih =>
    by_cases ha : a.1 = true
    · rcases a with ⟨a1, d⟩
      dsimp at ha
      subst ha
      obtain ⟨q, hq⟩ := exists_walk_list_one L
      let s : G0 := (FreeGroup.mk [(true, d)], -1)
      have hmul : s * (FreeGroup.mk L, 1) = (FreeGroup.mk ((true, d) :: L), -1) := by
        ext
        · change FreeGroup.mk [(true, d)] * FreeGroup.mk L = FreeGroup.mk ((true, d) :: L)
          rfl
        · simp [s]
      let hq' := (leftMulWalk s q).copy (mul_one s) hmul
      refine ⟨.cons (adj_one_step_neg d) hq', ?_⟩
      simp [hq', length_leftMulWalk, hq]
    · have hBL : ∃ x ∈ L, x.1 = true := by
        rcases hB with ⟨x, hx, hxt⟩
        rcases List.mem_cons.mp hx with rfl | hxL
        · exact absurd hxt ha
        · exact ⟨x, hxL, hxt⟩
      obtain ⟨q, hq⟩ := ih hBL
      let s : G0 := (FreeGroup.mk [a], 1)
      have hmul : s * (FreeGroup.mk L, -1) = (FreeGroup.mk (a :: L), -1) := by
        ext
        · change FreeGroup.mk [a] * FreeGroup.mk L = FreeGroup.mk (a :: L)
          rfl
        · simp [s]
      let hq' := (leftMulWalk s q).copy (mul_one s) hmul
      refine ⟨.cons (adj_one_step a) hq', ?_⟩
      simp [hq', length_leftMulWalk, hq]

private lemma exists_walk_one_neg :
    ∃ p : (cayleyGraph S0).Walk (1 : G0) ((1 : F2), (-1 : ℤˣ)), p.length = 2 := by
  have h1 : (cayleyGraph S0).Adj (1 : G0) (genB, 1) := by
    rw [genB_eq]; exact adj_one_step (true, true)
  have h2 : (cayleyGraph S0).Adj (genB, (1 : ℤˣ)) ((1 : F2), (-1 : ℤˣ)) := by
    have hstep := adj_left_mul (genB, (1 : ℤˣ)) (adj_one_step_neg false)
    rw [mul_one] at hstep
    have hprod : (genB, (1 : ℤˣ)) * (FreeGroup.mk [(true, false)], (-1 : ℤˣ)) = (1, -1) := by
      rw [← genB_inv_eq]
      ext <;> simp
    rw [hprod] at hstep
    exact hstep
  exact ⟨.cons h1 (.cons h2 .nil), rfl⟩

private lemma exists_walk_phi (g : G0) :
    ∃ p : (cayleyGraph S0).Walk (1 : G0) g, p.length = phi g := by
  rcases g with ⟨w, c⟩
  rcases Int.units_eq_one_or c with rfl | rfl
  · obtain ⟨p, hp⟩ := exists_walk_list_one w.toWord
    refine ⟨p.copy rfl (Prod.ext FreeGroup.mk_toWord rfl), ?_⟩
    simp [phi, hp]
  · by_cases hB : hasB w
    · obtain ⟨p, hp⟩ := exists_walk_list_neg w.toWord hB
      refine ⟨p.copy rfl (Prod.ext FreeGroup.mk_toWord rfl), ?_⟩
      simp [phi, hB, hp]
    · obtain ⟨p1, hp1⟩ := exists_walk_list_one w.toWord
      obtain ⟨p2, hp2⟩ := exists_walk_one_neg
      have hmul : (w, (1 : ℤˣ)) * (1, -1) = (w, -1) := by ext <;> simp
      let p1' : (cayleyGraph S0).Walk (1 : G0) (w, (1 : ℤˣ)) :=
        p1.copy rfl (Prod.ext FreeGroup.mk_toWord rfl)
      let p2' : (cayleyGraph S0).Walk (w, (1 : ℤˣ)) (w, (-1 : ℤˣ)) :=
        (leftMulWalk (w, (1 : ℤˣ)) p2).copy (mul_one _) hmul
      refine ⟨p1'.append p2', ?_⟩
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [p1', p2', phi, hB, hne, hp1, length_leftMulWalk, hp2]

private lemma dist_one_eq_phi (g : G0) : (cayleyGraph S0).dist 1 g = phi g := by
  obtain ⟨p, hp⟩ := exists_walk_phi g
  have hreach : (cayleyGraph S0).Reachable 1 g := ⟨p⟩
  have hle : (cayleyGraph S0).dist 1 g ≤ phi g := by
    rw [← hp]
    exact SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hge : phi g ≤ (cayleyGraph S0).dist 1 g := by
    have := phi_le_walk_length q
    rw [phi_one, zero_add, hq] at this
    exact this
  omega

private lemma dist_left_mul (x u v : G0) :
    (cayleyGraph S0).dist (x * u) (x * v) = (cayleyGraph S0).dist u v := by
  have hr1 : (cayleyGraph S0).Reachable u v := by
    obtain ⟨pu, _⟩ := exists_walk_phi u
    obtain ⟨pv, _⟩ := exists_walk_phi v
    exact ⟨pu.reverse.append pv⟩
  have hr2 : (cayleyGraph S0).Reachable (x * u) (x * v) := by
    obtain ⟨p⟩ := hr1
    exact ⟨leftMulWalk x p⟩
  obtain ⟨p1, hp1⟩ := hr1.exists_walk_length_eq_dist
  obtain ⟨p2, hp2⟩ := hr2.exists_walk_length_eq_dist
  have hle : (cayleyGraph S0).dist (x * u) (x * v) ≤ (cayleyGraph S0).dist u v := by
    calc (cayleyGraph S0).dist (x * u) (x * v)
        ≤ (leftMulWalk x p1).length := SimpleGraph.dist_le _
      _ = p1.length := length_leftMulWalk x p1
      _ = (cayleyGraph S0).dist u v := hp1
  have hge : (cayleyGraph S0).dist u v ≤ (cayleyGraph S0).dist (x * u) (x * v) := by
    let q := (leftMulWalk x⁻¹ p2).copy (inv_mul_cancel_left x u) (inv_mul_cancel_left x v)
    calc (cayleyGraph S0).dist u v
        ≤ q.length := SimpleGraph.dist_le q
      _ = p2.length := by simp [q, length_leftMulWalk]
      _ = (cayleyGraph S0).dist (x * u) (x * v) := hp2
  omega

private lemma dist_eq_phi (x y : G0) : (cayleyGraph S0).dist x y = phi (x⁻¹ * y) := by
  have h := dist_left_mul x⁻¹ x y
  rw [inv_mul_cancel] at h
  rw [← h, dist_one_eq_phi]

private def lcp : List (Bool × Bool) → List (Bool × Bool) → ℕ
  | a :: xs, b :: ys => if a = b then 1 + lcp xs ys else 0
  | _, _ => 0

private lemma lcp_ultrametric :
    ∀ u v w : List (Bool × Bool), min (lcp u w) (lcp u v) ≤ lcp v w
  | [], _, _ => by simp [lcp]
  | _ :: _, [], _ => by simp [lcp]
  | _ :: _, _, [] => by simp [lcp]
  | a :: us, b :: vs, c :: ws => by
    simp only [lcp]
    by_cases hab : a = b
    · by_cases hac : a = c
      · have hbc : b = c := hab.symm.trans hac
        simp only [hab, hbc, ↓reduceIte]
        have ih := lcp_ultrametric us vs ws
        omega
      · simp [hac]
    · simp [hab]

private lemma isChain_append_last {α : Type*} {R : α → α → Prop}
    (xs : List α) (a : α) (ys : List α)
    (h1 : List.IsChain R (xs ++ [a])) (h2 : List.IsChain R ys)
    (hlink : ∀ b, ys.head? = some b → R a b) :
    List.IsChain R (xs ++ [a] ++ ys) := by
  induction xs with
  | nil =>
    cases ys with
    | nil => exact List.IsChain.singleton a
    | cons b bs =>
      exact List.IsChain.cons_cons (hlink b rfl) h2
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h1 ⊢
      cases h1 with
      | cons_cons hxa _ =>
        exact List.IsChain.cons_cons hxa (ih (List.IsChain.singleton a))
    | cons x2 xs' =>
      simp only [List.cons_append] at h1 ⊢
      cases h1 with
      | cons_cons hxx hrest =>
        exact List.IsChain.cons_cons hxx (ih hrest)

private lemma isReduced_invRev {L : List (Bool × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) := by
  rw [FreeGroup.isReduced_iff_reduce_eq] at hL ⊢
  rw [FreeGroup.reduce_invRev, hL]

private lemma isReduced_tail {a : Bool × Bool} {xs : List (Bool × Bool)}
    (h : FreeGroup.IsReduced (a :: xs)) : FreeGroup.IsReduced xs := by
  cases xs with
  | nil => exact List.IsChain.nil
  | cons b bs =>
    cases h with
    | cons_cons _ hrest => exact hrest

private lemma len_inv_mul_add_two_lcp :
    ∀ (L1 L2 : List (Bool × Bool)),
      FreeGroup.IsReduced L1 → FreeGroup.IsReduced L2 →
      ((FreeGroup.mk L1)⁻¹ * FreeGroup.mk L2).toWord.length + 2 * lcp L1 L2 =
        L1.length + L2.length
  | [], L2, _, h2 => by
    have hr : FreeGroup.reduce L2 = L2 := FreeGroup.isReduced_iff_reduce_eq.mp h2
    have hm : (FreeGroup.mk ([] : List (Bool × Bool)))⁻¹ * FreeGroup.mk L2 = FreeGroup.mk L2 := by
      change (1 : F2)⁻¹ * FreeGroup.mk L2 = FreeGroup.mk L2
      simp
    rw [hm, FreeGroup.toWord_mk, hr]
    simp [lcp]
  | a :: xs, L2, h1, h2 => by
    cases L2 with
    | nil =>
      have hm : (FreeGroup.mk (a :: xs))⁻¹ * FreeGroup.mk ([] : List (Bool × Bool)) =
          (FreeGroup.mk (a :: xs))⁻¹ := by
        change (FreeGroup.mk (a :: xs))⁻¹ * 1 = _
        simp
      rw [hm, len_inv, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp h1]
      simp [lcp]
    | cons b ys =>
      by_cases hab : a = b
      · subst hab
        have hcons : ∀ (zs : List (Bool × Bool)),
            FreeGroup.mk (a :: zs) = FreeGroup.mk [a] * FreeGroup.mk zs := fun _ => rfl
        have hm : (FreeGroup.mk (a :: xs))⁻¹ * FreeGroup.mk (a :: ys) =
            (FreeGroup.mk xs)⁻¹ * FreeGroup.mk ys := by
          rw [hcons xs, hcons ys, mul_inv_rev, mul_assoc, ← mul_assoc (FreeGroup.mk [a])⁻¹,
            inv_mul_cancel, one_mul]
        rw [hm]
        have ih := len_inv_mul_add_two_lcp xs ys (isReduced_tail h1) (isReduced_tail h2)
        simp only [lcp, ↓reduceIte, List.length_cons]
        omega
      · have hred_inv : FreeGroup.IsReduced (FreeGroup.invRev (a :: xs)) := isReduced_invRev h1
        have hinv_eq : FreeGroup.invRev (a :: xs) = FreeGroup.invRev xs ++ [(a.1, !a.2)] := by
          simp [FreeGroup.invRev]
        have hlink : ∀ q, (b :: ys).head? = some q →
            ((a.1, !a.2).1 = q.1 → (a.1, !a.2).2 = q.2) := by
          intro q hq heq
          simp only [List.head?_cons, Option.some.injEq] at hq
          subst hq
          rcases a with ⟨a1, a2⟩
          rcases b with ⟨b1, b2⟩
          dsimp at heq ⊢
          subst heq
          cases a2 <;> cases b2 <;> simp_all
        have hred_app : FreeGroup.IsReduced (FreeGroup.invRev (a :: xs) ++ (b :: ys)) := by
          rw [hinv_eq] at hred_inv ⊢
          exact isChain_append_last (FreeGroup.invRev xs) (a.1, !a.2) (b :: ys)
            hred_inv h2 hlink
        have htw : ((FreeGroup.mk (a :: xs))⁻¹ * FreeGroup.mk (b :: ys)).toWord =
            FreeGroup.invRev (a :: xs) ++ (b :: ys) := by
          rw [FreeGroup.toWord_mul, FreeGroup.toWord_inv, FreeGroup.toWord_mk,
            FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp h1,
            FreeGroup.isReduced_iff_reduce_eq.mp h2]
          exact FreeGroup.isReduced_iff_reduce_eq.mp hred_app
        rw [htw, List.length_append]
        have hlen_inv : (FreeGroup.invRev (a :: xs)).length = (a :: xs).length := by
          simp [FreeGroup.invRev]
        rw [hlen_inv]
        simp [lcp, hab]

private lemma free_four_point (a b c d : F2) :
    (a⁻¹ * b).toWord.length + (c⁻¹ * d).toWord.length ≤
      max ((a⁻¹ * c).toWord.length + (b⁻¹ * d).toWord.length)
          ((a⁻¹ * d).toWord.length + (b⁻¹ * c).toWord.length) := by
  let u := a⁻¹ * b
  let v := a⁻¹ * c
  let w := a⁻¹ * d
  have hcd : c⁻¹ * d = v⁻¹ * w := by simp [v, w, mul_assoc]
  have hbd : b⁻¹ * d = u⁻¹ * w := by simp [u, w, mul_assoc]
  have hbc : b⁻¹ * c = u⁻¹ * v := by simp [u, v, mul_assoc]
  rw [hcd, hbd, hbc]
  have hvw := len_inv_mul_add_two_lcp v.toWord w.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have huw := len_inv_mul_add_two_lcp u.toWord w.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have huv := len_inv_mul_add_two_lcp u.toWord v.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord] at hvw huw huv
  have hul := lcp_ultrametric u.toWord v.toWord w.toWord
  change u.toWord.length + (v⁻¹ * w).toWord.length ≤
    max (v.toWord.length + (u⁻¹ * w).toWord.length)
        (w.toWord.length + (u⁻¹ * v).toWord.length)
  omega

private lemma hyperbolic_S0 : FourPointHyperbolic (cayleyGraph S0) := by
  refine ⟨4, ?_⟩
  intro a b c d
  rw [dist_eq_phi a b, dist_eq_phi c d, dist_eq_phi a c, dist_eq_phi b d,
    dist_eq_phi a d, dist_eq_phi b c]
  have hab := phi_le_len_add_two (a⁻¹ * b)
  have hcd := phi_le_len_add_two (c⁻¹ * d)
  have hac := len_le_phi (a⁻¹ * c)
  have hbd := len_le_phi (b⁻¹ * d)
  have had := len_le_phi (a⁻¹ * d)
  have hbc := len_le_phi (b⁻¹ * c)
  have hfp := free_four_point a.1 b.1 c.1 d.1
  change (a⁻¹ * b).1.toWord.length + 2 ≥ phi (a⁻¹ * b) at hab
  change (c⁻¹ * d).1.toWord.length + 2 ≥ phi (c⁻¹ * d) at hcd
  have h1 : (a⁻¹ * b).1 = a.1⁻¹ * b.1 := rfl
  have h2 : (c⁻¹ * d).1 = c.1⁻¹ * d.1 := rfl
  have h3 : (a⁻¹ * c).1 = a.1⁻¹ * c.1 := rfl
  have h4 : (b⁻¹ * d).1 = b.1⁻¹ * d.1 := rfl
  have h5 : (a⁻¹ * d).1 = a.1⁻¹ * d.1 := rfl
  have h6 : (b⁻¹ * c).1 = b.1⁻¹ * c.1 := rfl
  rw [h1] at hab; rw [h2] at hcd; rw [h3] at hac; rw [h4] at hbd; rw [h5] at had; rw [h6] at hbc
  omega

private lemma isReduced_of_all_true (L : List (Bool × Bool)) (h : ∀ p ∈ L, p.2 = true) :
    FreeGroup.IsReduced L := by
  induction L with
  | nil => exact List.IsChain.nil
  | cons a L ih =>
    cases L with
    | nil => exact List.IsChain.singleton a
    | cons b bs =>
      have ha : a.2 = true := h a (by simp)
      have hb : b.2 = true := h b (by simp)
      exact List.IsChain.cons_cons (fun _ => by rw [ha, hb])
        (ih fun p hp => h p (by simp [hp]))

private lemma lcp_le_left :
    ∀ (L1 L2 : List (Bool × Bool)), lcp L1 L2 ≤ L1.length
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | a :: xs, b :: ys => by
    simp only [lcp, List.length_cons]
    split_ifs
    · have := lcp_le_left xs ys; omega
    · omega

private lemma lcp_eq_length_prefix :
    ∀ (L1 L2 : List (Bool × Bool)), lcp L1 L2 = L1.length → ∃ R, L2 = L1 ++ R
  | [], L2, _ => ⟨L2, rfl⟩
  | _ :: _, [], h => by simp [lcp] at h
  | a :: xs, b :: ys, h => by
    simp only [lcp, List.length_cons] at h
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte] at h
      obtain ⟨R, hR⟩ := lcp_eq_length_prefix xs ys (by omega)
      exact ⟨R, by simp [hR]⟩
    · simp only [hab, ↓reduceIte] at h
      omega

private def W (n : ℕ) : List (Bool × Bool) :=
  (true, true) :: (List.replicate n (false, true) ++ [(true, true)])

private def zSeq (n : ℕ) : G0 :=
  (FreeGroup.mk (W n), 1)

private def x0 : G0 := (genB, 1)
private def y0 : G0 := (genB, -1)

private lemma W_isReduced (n : ℕ) : FreeGroup.IsReduced (W n) := by
  apply isReduced_of_all_true
  intro p hp
  simp only [W, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | ⟨_, rfl⟩ | rfl <;> rfl

private lemma toWord_zSeq (n : ℕ) : (zSeq n).1.toWord = W n := by
  change (FreeGroup.mk (W n)).toWord = W n
  rw [FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_iff_reduce_eq.mp (W_isReduced n)

private lemma toWord_b_inv_zSeq (n : ℕ) :
    (genB⁻¹ * (zSeq n).1).toWord = List.replicate n (false, true) ++ [(true, true)] := by
  have hm : genB⁻¹ * (zSeq n).1 =
      FreeGroup.mk (List.replicate n (false, true) ++ [(true, true)]) := by
    change genB⁻¹ * FreeGroup.mk ((true, true) :: (List.replicate n (false, true) ++ [(true, true)])) = _
    have hcons : FreeGroup.mk ((true, true) :: (List.replicate n (false, true) ++ [(true, true)])) =
        genB * FreeGroup.mk (List.replicate n (false, true) ++ [(true, true)]) := rfl
    rw [hcons, inv_mul_cancel_left]
  rw [hm, FreeGroup.toWord_mk]
  apply FreeGroup.isReduced_iff_reduce_eq.mp
  apply isReduced_of_all_true
  intro p hp
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hp
  rcases hp with ⟨_, rfl⟩ | rfl <;> rfl

private lemma phi_x0 : phi x0 = 1 := by
  simp [phi, x0, genB, FreeGroup.toWord_of]

private lemma phi_y0 : phi y0 = 1 := by
  have hB : hasB genB := ⟨(true, true), by simp [genB, FreeGroup.toWord_of], rfl⟩
  unfold phi
  simp only [y0, hB, or_true, ↓reduceIte]
  simp [genB, FreeGroup.toWord_of]

private lemma zSeq_mem_inter (n : ℕ) :
    zSeq n ∈ cone (cayleyGraph S0) x0 ∩ cone (cayleyGraph S0) y0 := by
  have hphi_z : phi (zSeq n) = n + 2 := by
    unfold phi
    rw [toWord_zSeq]
    simp [zSeq, W]
  have hB_bz : hasB (genB⁻¹ * (zSeq n).1) :=
    ⟨(true, true), by simp [toWord_b_inv_zSeq], rfl⟩
  have hlen_bz : (genB⁻¹ * (zSeq n).1).toWord.length = n + 1 := by
    simp [toWord_b_inv_zSeq]
  constructor
  · change (cayleyGraph S0).dist 1 x0 + (cayleyGraph S0).dist x0 (zSeq n) =
      (cayleyGraph S0).dist 1 (zSeq n)
    rw [dist_one_eq_phi, dist_eq_phi, dist_one_eq_phi, phi_x0, hphi_z]
    have hphi_xz : phi (x0⁻¹ * zSeq n) = n + 1 := by
      have h1 : (x0⁻¹ * zSeq n).1 = genB⁻¹ * (zSeq n).1 := rfl
      unfold phi
      rw [h1]
      simp [hB_bz, hlen_bz]
    rw [hphi_xz]
    omega
  · change (cayleyGraph S0).dist 1 y0 + (cayleyGraph S0).dist y0 (zSeq n) =
      (cayleyGraph S0).dist 1 (zSeq n)
    rw [dist_one_eq_phi, dist_eq_phi, dist_one_eq_phi, phi_y0, hphi_z]
    have hphi_yz : phi (y0⁻¹ * zSeq n) = n + 1 := by
      have h1 : (y0⁻¹ * zSeq n).1 = genB⁻¹ * (zSeq n).1 := rfl
      unfold phi
      rw [h1]
      simp [hB_bz, hlen_bz]
    rw [hphi_yz]
    omega

private lemma prefix_of_rep_snoc {n : ℕ} {L' R : List (Bool × Bool)}
    (h : L' ++ R = List.replicate n (false, true) ++ [(true, true)])
    (hR : R ≠ []) :
    ∀ p ∈ L', p = (false, true) := by
  intro p hp
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
  have hlen : L'.length + R.length = n + 1 := by
    have := congrArg List.length h
    simp at this
    exact this
  have hRpos : 0 < R.length := List.length_pos_of_ne_nil hR
  have hk_lt_n : k < n := by omega
  have h1 : (L' ++ R)[k]'(by rw [List.length_append]; omega) = L'[k] :=
    List.getElem_append_left hk
  have h2 : (List.replicate n (false, true) ++ [(true, true)])[k]'(by simp; omega) =
      (false, true) := by
    rw [List.getElem_append_left (by simp; exact hk_lt_n)]
    simp
  have h3 : (L' ++ R)[k]'(by rw [List.length_append]; omega) =
      (List.replicate n (false, true) ++ [(true, true)])[k]'(by simp; omega) := by
    simp [h]
  rw [← hget, ← h1, h3, h2]

private lemma root_eq_zSeq {n : ℕ} {r : G0}
    (hr : r ∈ cone (cayleyGraph S0) x0 ∩ cone (cayleyGraph S0) y0)
    (hz : zSeq n ∈ cone (cayleyGraph S0) r) :
    r = zSeq n := by
  rcases r with ⟨u, c⟩
  have hcone_r : phi (u, c) + phi ((u, c)⁻¹ * zSeq n) = phi (zSeq n) := by
    simpa [cone, dist_one_eq_phi, dist_eq_phi] using hz
  have hphi_z : phi (zSeq n) = (W n).length := by
    unfold phi
    rw [toWord_zSeq]
    simp [zSeq]
  have hlu : u.toWord.length ≤ phi (u, c) := len_le_phi (u, c)
  have hluz : (u⁻¹ * (zSeq n).1).toWord.length ≤ phi ((u, c)⁻¹ * zSeq n) :=
    len_le_phi ((u, c)⁻¹ * zSeq n)
  have hlcp := len_inv_mul_add_two_lcp u.toWord (zSeq n).1.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord, toWord_zSeq] at hlcp
  have hlcp_le : lcp u.toWord (W n) ≤ u.toWord.length := lcp_le_left u.toWord (W n)
  have hphi_u_eq : phi (u, c) = u.toWord.length := by omega
  have hlcp_eq : lcp u.toWord (W n) = u.toWord.length := by omega
  obtain ⟨R, hR⟩ := lcp_eq_length_prefix u.toWord (W n) hlcp_eq
  cases hu : u.toWord with
  | nil =>
    have hu1 : u = 1 := by
      apply FreeGroup.toWord_injective
      rw [hu, FreeGroup.toWord_one]
    subst hu1
    have hc1 : c = 1 := by
      rcases Int.units_eq_one_or c with rfl | rfl
      · rfl
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        have hnb : ¬ hasB (1 : F2) := by simp [hasB, FreeGroup.toWord_one]
        simp [phi, hne, hnb, FreeGroup.toWord_one] at hphi_u_eq
    subst hc1
    have hx := hr.1
    change (cayleyGraph S0).dist 1 x0 + (cayleyGraph S0).dist x0 (1, 1) =
      (cayleyGraph S0).dist 1 (1, 1) at hx
    rw [dist_one_eq_phi, dist_eq_phi, dist_one_eq_phi, phi_x0] at hx
    have hphi11 : phi ((1 : F2), (1 : ℤˣ)) = 0 := phi_one
    rw [hphi11] at hx
    omega
  | cons a L' =>
    cases R with
    | nil =>
      rw [hu, List.append_nil] at hR
      have huw : u = (zSeq n).1 := by
        apply FreeGroup.toWord_injective
        rw [hu, toWord_zSeq, hR]
      have hphi_u_W : phi (u, c) = (W n).length := by rw [hphi_u_eq, hu, hR]
      have hrem : phi ((u, c)⁻¹ * zSeq n) = 0 := by omega
      have hprod : (u, c)⁻¹ * zSeq n = ((1 : F2), c⁻¹) := by
        ext
        · change u⁻¹ * (zSeq n).1 = 1
          rw [huw, inv_mul_cancel]
        · simp [zSeq]
      rw [hprod] at hrem
      have hc1 : c = 1 := by
        rcases Int.units_eq_one_or c with rfl | rfl
        · rfl
        · have hnb : ¬ hasB (1 : F2) := by simp [hasB, FreeGroup.toWord_one]
          simp [phi, hnb, FreeGroup.toWord_one] at hrem
      exact Prod.ext huw hc1
    | cons r0 rs =>
      rw [hu, W, List.cons_append] at hR
      have ha : a = (true, true) := (List.cons.inj hR).1.symm
      have hrest : L' ++ (r0 :: rs) = List.replicate n (false, true) ++ [(true, true)] :=
        (List.cons.inj hR).2.symm
      subst ha
      have hL'all : ∀ p ∈ L', p = (false, true) :=
        prefix_of_rep_snoc hrest (List.cons_ne_nil r0 rs)
      have hu_eq : u = genB * FreeGroup.mk L' := by
        have h1 : u = FreeGroup.mk u.toWord := FreeGroup.mk_toWord.symm
        rw [hu] at h1
        exact h1
      have hbu : genB⁻¹ * u = FreeGroup.mk L' := by
        rw [hu_eq, inv_mul_cancel_left]
      have hL'red : FreeGroup.IsReduced L' :=
        isReduced_of_all_true L' fun p hp => by rw [hL'all p hp]
      have htw_bu : (genB⁻¹ * u).toWord = L' := by
        rw [hbu, FreeGroup.toWord_mk]
        exact FreeGroup.isReduced_iff_reduce_eq.mp hL'red
      have hnb_bu : ¬ hasB (genB⁻¹ * u) := by
        rintro ⟨p, hp, hpt⟩
        rw [htw_bu] at hp
        have := hL'all p hp
        rw [this] at hpt
        exact Bool.noConfusion hpt
      have hphi_bu_neg : phi (genB⁻¹ * u, (-1 : ℤˣ)) = L'.length + 2 := by
        have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp [phi, hne, hnb_bu, htw_bu]
      have hphi_u_len : phi (u, c) = L'.length + 1 := by
        rw [hphi_u_eq, hu, List.length_cons]
      have hx : 1 + phi (genB⁻¹ * u, c) = L'.length + 1 := by
        have := hr.1
        change (cayleyGraph S0).dist 1 x0 + (cayleyGraph S0).dist x0 (u, c) =
          (cayleyGraph S0).dist 1 (u, c) at this
        rw [dist_one_eq_phi, dist_eq_phi, dist_one_eq_phi, phi_x0, hphi_u_len] at this
        have hprod : x0⁻¹ * (u, c) = (genB⁻¹ * u, c) := by ext <;> simp [x0]
        rw [hprod] at this
        exact this
      have hy : 1 + phi (genB⁻¹ * u, (-1 : ℤˣ) * c) = L'.length + 1 := by
        have := hr.2
        change (cayleyGraph S0).dist 1 y0 + (cayleyGraph S0).dist y0 (u, c) =
          (cayleyGraph S0).dist 1 (u, c) at this
        rw [dist_one_eq_phi, dist_eq_phi, dist_one_eq_phi, phi_y0, hphi_u_len] at this
        have hprod : y0⁻¹ * (u, c) = (genB⁻¹ * u, (-1 : ℤˣ) * c) := by
          ext
          · rfl
          · simp [y0]
        rw [hprod] at this
        exact this
      rcases Int.units_eq_one_or c with rfl | rfl
      · rw [mul_one, hphi_bu_neg] at hy
        omega
      · rw [hphi_bu_neg] at hx
        omega

end MO284442

theorem OMA.solution : type_of% @OMA.S_mo_284442.main := by
  intro hall
  obtain ⟨roots, hroots⟩ := hall MO284442.G0 MO284442.S0 MO284442.S0_symm
    MO284442.closure_S0_eq_top MO284442.hyperbolic_S0 MO284442.x0 MO284442.y0
  let N : ℕ := roots.sup fun r => r.1.toWord.length
  have hmem : MO284442.zSeq N ∈
      ⋃ z ∈ roots, cone (cayleyGraph MO284442.S0) z := by
    rw [← hroots]
    exact MO284442.zSeq_mem_inter N
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨r, hr_roots, hz_in_r⟩ := hmem
  have hr_self : r ∈ cone (cayleyGraph MO284442.S0) r := by
    simp [cone, SimpleGraph.dist_self]
  have hr_inter : r ∈ cone (cayleyGraph MO284442.S0) MO284442.x0 ∩
      cone (cayleyGraph MO284442.S0) MO284442.y0 := by
    rw [hroots, Set.mem_iUnion₂]
    exact ⟨r, hr_roots, hr_self⟩
  have heq : r = MO284442.zSeq N := MO284442.root_eq_zSeq hr_inter hz_in_r
  have hle : r.1.toWord.length ≤ N :=
    Finset.le_sup (f := fun g : MO284442.G0 => g.1.toWord.length) hr_roots
  rw [heq, MO284442.toWord_zSeq] at hle
  simp [MO284442.W] at hle
