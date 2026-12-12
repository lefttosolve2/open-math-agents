import OMAStatements.S_mo_296479

namespace OMA.S_mo_296479

section GroupLemmas

variable {A : Type} (G : Grp A)

private theorem grp_inv_one : G.inv G.one = G.one := by
  have h1 : G.mul (G.inv G.one) G.one = G.one := G.inv_mul G.one
  rw [G.mul_one] at h1
  exact h1

private theorem grp_cancel_left {a b c : A} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_inv (a : A) : G.inv (G.inv a) = a := by
  apply grp_cancel_left G (a := G.inv a)
  rw [G.mul_inv, G.inv_mul]

private theorem grp_inv_mul_rev (a b : A) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_cancel_left G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]

private theorem grp_mul_inv_cancel_right (a b : A) : G.mul (G.mul a b) (G.inv b) = a := by
  rw [G.mul_assoc, G.mul_inv, G.mul_one]

private theorem grp_inv_mul_cancel_right (a b : A) : G.mul (G.mul a (G.inv b)) b = a := by
  rw [G.mul_assoc, G.inv_mul, G.mul_one]

private theorem grp_inv_mul_cancel_left (a b : A) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private theorem grp_mul_inv_cancel_left (a b : A) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private theorem comm_one_left (b : A) : comm G G.one b = G.one := by
  unfold comm
  rw [G.one_mul, grp_inv_one, G.mul_one, G.mul_inv]

private theorem comm_one_right (a : A) : comm G a G.one = G.one := by
  unfold comm
  rw [G.mul_one, G.mul_inv, grp_inv_one, G.mul_one]

private theorem comm_inv (a b : A) : G.inv (comm G a b) = comm G b a := by
  unfold comm
  rw [grp_inv_mul_rev, grp_inv_inv, grp_inv_mul_rev, grp_inv_inv, grp_inv_mul_rev]
  simp only [G.mul_assoc]

private theorem comm_eq_conj_mul_inv (a b : A) : comm G a b = G.mul (conj G a b) (G.inv b) := rfl

private theorem conj_one (g : A) : conj G g G.one = G.one := by
  unfold conj
  rw [G.mul_one, G.mul_inv]

private theorem conj_mul (g a b : A) : conj G g (G.mul a b) = G.mul (conj G g a) (conj G g b) := by
  unfold conj
  rw [G.mul_assoc (G.mul g a) (G.inv g), G.mul_assoc g b (G.inv g),
      grp_inv_mul_cancel_left, ← G.mul_assoc g a b, ← G.mul_assoc (G.mul g a) b (G.inv g)]

private theorem witt_hall_left (a b c : A) :
    comm G (G.mul a b) c = G.mul (conj G a (comm G b c)) (comm G a c) := by
  unfold comm conj
  simp only [grp_inv_mul_rev, G.mul_assoc]
  rw [grp_inv_mul_cancel_left G a, grp_inv_mul_cancel_left G c]

private theorem left_linearity_group_id (u₁ u₂ v₀ w₁ w₂ v₁ : A) :
    G.mul (comm G (G.mul u₁ u₂) v₀) (G.inv (comm G (G.mul w₁ w₂) v₁)) =
      G.mul
        (G.mul
          (conj G (conj G u₁ (comm G u₂ v₀)) (G.mul (comm G u₁ v₀) (G.inv (comm G w₁ v₁))))
          (conj G u₁ (G.mul (comm G u₂ v₀) (G.inv (comm G w₂ v₁)))))
        (conj G u₁ (comm G (comm G w₂ v₁) (G.mul (G.inv u₁) w₁))) := by
  rw [witt_hall_left G u₁ u₂ v₀, witt_hall_left G w₁ w₂ v₁, grp_inv_mul_rev G]
  let A₁ := conj G u₁ (comm G u₂ v₀)
  let B := comm G w₂ v₁
  let S₁ := G.mul (comm G u₁ v₀) (G.inv (comm G w₁ v₁))
  let k := G.mul (G.inv u₁) w₁
  have hLHS :
      G.mul (G.mul A₁ (comm G u₁ v₀))
        (G.mul (G.inv (comm G w₁ v₁)) (G.inv (conj G w₁ B))) =
      G.mul (G.mul A₁ S₁) (G.inv (conj G w₁ B)) := by
    simp only [S₁, G.mul_assoc]
  rw [hLHS]
  have hAinv : G.mul (G.inv A₁) (conj G u₁ (G.mul (comm G u₂ v₀) (G.inv B))) =
      conj G u₁ (G.inv B) := by
    rw [conj_mul G u₁ (comm G u₂ v₀) (G.inv B), grp_inv_mul_cancel_left G A₁]
  have hRHS1 :
      G.mul (conj G A₁ S₁) (conj G u₁ (G.mul (comm G u₂ v₀) (G.inv B))) =
      G.mul (G.mul A₁ S₁) (conj G u₁ (G.inv B)) := by
    unfold conj
    rw [G.mul_assoc (G.mul A₁ S₁) (G.inv A₁)]
    have h1 : G.mul (G.inv A₁) (G.mul (G.mul u₁ (G.mul (comm G u₂ v₀) (G.inv B))) (G.inv u₁)) =
        G.mul (G.mul u₁ (G.inv B)) (G.inv u₁) := hAinv
    rw [h1]
  rw [hRHS1, G.mul_assoc (G.mul A₁ S₁)]
  congr 1
  have hconj_inv : G.inv (conj G w₁ B) = conj G w₁ (G.inv B) := by
    unfold conj
    rw [grp_inv_mul_rev, grp_inv_inv, grp_inv_mul_rev, G.mul_assoc]
  rw [hconj_inv, ← conj_mul G u₁]
  have hBk : G.mul (G.inv B) (comm G B k) = conj G k (G.inv B) := by
    unfold comm conj
    simp only [G.mul_assoc]
    rw [grp_inv_mul_cancel_left G B]
  rw [hBk]
  have hconj_comp : ∀ x y z : A, conj G x (conj G y z) = conj G (G.mul x y) z := by
    intro x y z
    unfold conj
    rw [grp_inv_mul_rev G x y]
    simp only [G.mul_assoc]
  rw [hconj_comp]
  have huk : G.mul u₁ k = w₁ := by
    dsimp [k]
    rw [grp_mul_inv_cancel_left G u₁]
  rw [huk]

end GroupLemmas

section SimplicialLemmas

variable (G : SimplicialGroup)

private theorem d_comm (n i : Nat) (x y : G.obj (n + 1)) (hi : i ≤ n + 1) :
    G.d n i (comm (G.grp (n + 1)) x y) = comm (G.grp n) (G.d n i x) (G.d n i y) := by
  unfold comm
  rw [G.d_mul n i _ _ hi, G.d_mul n i _ _ hi, G.d_mul n i _ _ hi,
      G.d_inv n i _ hi, G.d_inv n i _ hi]

private theorem d_conj (n i : Nat) (g z : G.obj (n + 1)) (hi : i ≤ n + 1) :
    G.d n i (conj (G.grp (n + 1)) g z) = conj (G.grp n) (G.d n i g) (G.d n i z) := by
  unfold conj
  rw [G.d_mul n i _ _ hi, G.d_mul n i _ _ hi, G.d_inv n i _ hi]

private theorem mooreBoundary_isCycle (m : Nat) (x : G.obj (m + 1))
    (hx : IsMooreBoundary G (m + 1) x) : IsMooreCycle G (m + 1) x := by
  rcases hx with ⟨u, hu, rfl⟩
  intro i hi
  have hdd := G.dd m 0 (i + 1) u (by omega) (by omega)
  have hsub : i + 1 - 1 = i := by omega
  rw [hsub] at hdd
  rw [← hdd, hu (i + 1) (by omega) (by omega), G.d_one m 0 (by omega)]

private theorem mooreCycle_mul (m : Nat) {x y : G.obj (m + 1)}
    (hx : IsMooreCycle G (m + 1) x) (hy : IsMooreCycle G (m + 1) y) :
    IsMooreCycle G (m + 1) ((G.grp (m + 1)).mul x y) := by
  intro i hi
  rw [G.d_mul m i x y hi, hx i hi, hy i hi, (G.grp m).one_mul]

private theorem mooreCycle_inv (m : Nat) {x : G.obj (m + 1)}
    (hx : IsMooreCycle G (m + 1) x) :
    IsMooreCycle G (m + 1) ((G.grp (m + 1)).inv x) := by
  intro i hi
  rw [G.d_inv m i x hi, hx i hi, grp_inv_one]

private theorem mooreBoundary_one (m : Nat) : IsMooreBoundary G m (G.grp m).one := by
  refine ⟨(G.grp (m + 1)).one, ?_, G.d_one m 0 (by omega)⟩
  intro i _ hi
  exact G.d_one m i hi

private theorem mooreBoundary_mul (m : Nat) {x y : G.obj m}
    (hx : IsMooreBoundary G m x) (hy : IsMooreBoundary G m y) :
    IsMooreBoundary G m ((G.grp m).mul x y) := by
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  refine ⟨(G.grp (m + 1)).mul u v, ?_, G.d_mul m 0 u v (by omega)⟩
  intro i hi1 hi2
  rw [G.d_mul m i u v hi2, hu i hi1 hi2, hv i hi1 hi2, (G.grp m).one_mul]

private theorem mooreBoundary_inv (m : Nat) {x : G.obj m}
    (hx : IsMooreBoundary G m x) :
    IsMooreBoundary G m ((G.grp m).inv x) := by
  rcases hx with ⟨u, hu, rfl⟩
  refine ⟨(G.grp (m + 1)).inv u, ?_, G.d_inv m 0 u (by omega)⟩
  intro i hi1 hi2
  rw [G.d_inv m i u hi2, hu i hi1 hi2, grp_inv_one]

private theorem homotopic_refl (m : Nat) (x : G.obj m) : Homotopic G m x x := by
  unfold Homotopic
  rw [(G.grp m).mul_inv]
  exact mooreBoundary_one G m

private theorem homotopic_symm (m : Nat) {x y : G.obj m} (h : Homotopic G m x y) :
    Homotopic G m y x := by
  unfold Homotopic at h ⊢
  have hinv := mooreBoundary_inv G m h
  rw [grp_inv_mul_rev (G.grp m), grp_inv_inv (G.grp m)] at hinv
  exact hinv

private theorem homotopic_trans (m : Nat) {x y z : G.obj m}
    (h1 : Homotopic G m x y) (h2 : Homotopic G m y z) :
    Homotopic G m x z := by
  unfold Homotopic at h1 h2 ⊢
  have hm := mooreBoundary_mul G m h1 h2
  rw [(G.grp m).mul_assoc, grp_inv_mul_cancel_left (G.grp m)] at hm
  exact hm

/-- Core theorem resolving Tim Porter's Witt-Hall action question:
for any `m ≥ 1`, any `g ∈ G_m` with `d_0 g = 1`, and any Moore `m`-cycle `z ∈ Z_m(NG)`,
the commutator `[g, z]` is a Moore `m`-boundary via `U = s_0([g, z]) · [s_1 g, s_0 z]⁻¹`. -/
private theorem comm_boundary_of_d0_one (m : Nat) (g z : G.obj (m + 1))
    (hg : G.d m 0 g = (G.grp m).one) (hz : IsMooreCycle G (m + 1) z) :
    IsMooreBoundary G (m + 1) (comm (G.grp (m + 1)) g z) := by
  let c := comm (G.grp (m + 1)) g z
  let W := comm (G.grp (m + 2)) (G.s (m + 1) 1 g) (G.s (m + 1) 0 z)
  let U := (G.grp (m + 2)).mul (G.s (m + 1) 0 c) ((G.grp (m + 2)).inv W)
  refine ⟨U, ?_, ?_⟩
  · intro i hi1 hi2
    have hdi : G.d (m + 1) i U =
        (G.grp (m + 1)).mul (G.d (m + 1) i (G.s (m + 1) 0 c))
          ((G.grp (m + 1)).inv (G.d (m + 1) i W)) := by
      rw [G.d_mul (m + 1) i _ _ hi2, G.d_inv (m + 1) i _ hi2]
    rw [hdi]
    by_cases h1 : i = 1
    · subst h1
      rw [G.ds_succ (m + 1) 0 c (by omega)]
      have hW1 : G.d (m + 1) 1 W = c := by
        rw [d_comm G (m + 1) 1 _ _ (by omega),
            G.ds_eq (m + 1) 1 g (by omega),
            G.ds_succ (m + 1) 0 z (by omega)]
      rw [hW1, (G.grp (m + 1)).mul_inv]
    · have hi_gt : 1 < i := by omega
      have hsc : G.d (m + 1) i (G.s (m + 1) 0 c) = (G.grp (m + 1)).one := by
        rw [G.ds_gt m i 0 c (by omega) hi2,
            d_comm G m (i - 1) g z (by omega),
            hz (i - 1) (by omega), comm_one_right, G.s_one m 0 (by omega)]
      have hW : G.d (m + 1) i W = (G.grp (m + 1)).one := by
        rw [d_comm G (m + 1) i _ _ hi2,
            G.ds_gt m i 0 z (by omega) hi2,
            hz (i - 1) (by omega), G.s_one m 0 (by omega), comm_one_right]
      rw [hsc, hW, grp_inv_one, (G.grp (m + 1)).one_mul]
  · rw [G.d_mul (m + 1) 0 _ _ (by omega),
        G.d_inv (m + 1) 0 _ (by omega),
        G.ds_eq (m + 1) 0 c (by omega),
        d_comm G (m + 1) 0 _ _ (by omega),
        G.ds_lt m 0 1 g (by omega) (by omega),
        G.ds_eq (m + 1) 0 z (by omega),
        hg, G.s_one m 0 (by omega), comm_one_left,
        grp_inv_one, (G.grp (m + 1)).mul_one]

private theorem conj_homotopic_self (m : Nat) (g z : G.obj (m + 1))
    (hg : G.d m 0 g = (G.grp m).one) (hz : IsMooreCycle G (m + 1) z) :
    Homotopic G (m + 1) (conj (G.grp (m + 1)) g z) z := by
  unfold Homotopic
  rw [← comm_eq_conj_mul_inv (G.grp (m + 1)) g z]
  exact comm_boundary_of_d0_one G m g z hg hz

private theorem homotopic_mul_cycles (m : Nat) {x₁ x₂ y₁ y₂ : G.obj (m + 1)}
    (hx₁ : IsMooreCycle G (m + 1) x₁)
    (hx : Homotopic G (m + 1) x₁ x₂) (hy : Homotopic G (m + 1) y₁ y₂) :
    Homotopic G (m + 1) ((G.grp (m + 1)).mul x₁ y₁) ((G.grp (m + 1)).mul x₂ y₂) := by
  unfold Homotopic at hx hy ⊢
  have heq :
      (G.grp (m + 1)).mul ((G.grp (m + 1)).mul x₁ y₁)
        ((G.grp (m + 1)).inv ((G.grp (m + 1)).mul x₂ y₂)) =
      (G.grp (m + 1)).mul
        (conj (G.grp (m + 1)) x₁ ((G.grp (m + 1)).mul y₁ ((G.grp (m + 1)).inv y₂)))
        ((G.grp (m + 1)).mul x₁ ((G.grp (m + 1)).inv x₂)) := by
    unfold conj
    rw [grp_inv_mul_rev (G.grp (m + 1))]
    simp only [(G.grp (m + 1)).mul_assoc]
    rw [grp_inv_mul_cancel_left (G.grp (m + 1)) x₁]
  rw [heq]
  apply mooreBoundary_mul G (m + 1) _ hx
  have hcyc : IsMooreCycle G (m + 1) ((G.grp (m + 1)).mul y₁ ((G.grp (m + 1)).inv y₂)) :=
    mooreBoundary_isCycle G m _ hy
  have hconj : Homotopic G (m + 1)
      (conj (G.grp (m + 1)) x₁ ((G.grp (m + 1)).mul y₁ ((G.grp (m + 1)).inv y₂)))
      ((G.grp (m + 1)).mul y₁ ((G.grp (m + 1)).inv y₂)) :=
    conj_homotopic_self G m x₁ _ (hx₁ 0 (by omega)) hcyc
  have h1 : Homotopic G (m + 1) ((G.grp (m + 1)).mul y₁ ((G.grp (m + 1)).inv y₂))
      (G.grp (m + 1)).one := by
    unfold Homotopic
    rw [grp_inv_one, (G.grp (m + 1)).mul_one]
    exact hy
  have h2 := homotopic_trans G (m + 1) hconj h1
  unfold Homotopic at h2
  rw [grp_inv_one, (G.grp (m + 1)).mul_one] at h2
  exact h2

private theorem samelson11_isCycle (x y : G.obj 1)
    (hx : IsMooreCycle G 1 x) (hy : IsMooreCycle G 1 y) :
    IsMooreCycle G 2 (samelson11 G x y) := by
  intro i hi
  unfold samelson11
  rw [G.d_mul 1 i _ _ hi, G.d_inv 1 i _ hi,
      d_comm G 1 i _ _ hi, d_comm G 1 i _ _ hi]
  by_cases h0 : i = 0
  · subst h0
    rw [G.ds_lt 0 0 1 x (by omega) (by omega),
        G.ds_eq 1 0 y (by omega),
        G.ds_eq 1 0 x (by omega),
        G.ds_lt 0 0 1 y (by omega) (by omega),
        hx 0 (by omega), hy 0 (by omega),
        G.s_one 0 0 (by omega), comm_one_left, comm_one_right,
        grp_inv_one, (G.grp 1).one_mul]
  · by_cases h1 : i = 1
    · subst h1
      rw [G.ds_eq 1 1 x (by omega),
          G.ds_succ 1 0 y (by omega),
          G.ds_succ 1 0 x (by omega),
          G.ds_eq 1 1 y (by omega),
          (G.grp 1).mul_inv]
    · have h2 : i = 2 := by dsimp at hi; omega
      subst h2
      rw [G.ds_succ 1 1 x (by omega),
          G.ds_gt 0 2 0 y (by omega) (by omega),
          G.ds_gt 0 2 0 x (by omega) (by omega),
          G.ds_succ 1 1 y (by omega),
          hx 1 (by omega), hy 1 (by omega),
          G.s_one 0 0 (by omega), comm_one_right, comm_one_left,
          grp_inv_one, (G.grp 1).one_mul]

private theorem samelson11_symm (x y : G.obj 1)
    (hx : IsMooreCycle G 1 x) (hy : IsMooreCycle G 1 y) :
    Homotopic G 2 (samelson11 G y x) (samelson11 G x y) := by
  have hswap : samelson11 G y x =
      conj (G.grp 2) ((G.grp 2).inv (comm (G.grp 2) (G.s 1 0 x) (G.s 1 1 y)))
        (samelson11 G x y) := by
    unfold samelson11 conj
    rw [grp_inv_inv (G.grp 2), (G.grp 2).mul_assoc, grp_inv_mul_cancel_right (G.grp 2),
        comm_inv (G.grp 2) (G.s 1 0 x) (G.s 1 1 y),
        comm_inv (G.grp 2) (G.s 1 0 y) (G.s 1 1 x)]
  rw [hswap]
  apply conj_homotopic_self G 1 _ _ _ (samelson11_isCycle G x y hx hy)
  rw [G.d_inv 1 0 _ (by omega), d_comm G 1 0 _ _ (by omega),
      G.ds_lt 0 0 1 y (by omega) (by omega), hy 0 (by omega),
      G.s_one 0 0 (by omega), comm_one_right, grp_inv_one]

/-- Key 3-simplex `Q = [s_1 B, s_0 k]` killing the error factor `[B, k]` in left-linearity. -/
private theorem error_comm_boundary (x₁ x₂ y : G.obj 1)
    (hx₁ : IsMooreCycle G 1 x₁) (hx₂ : IsMooreCycle G 1 x₂) (hy : IsMooreCycle G 1 y) :
    IsMooreBoundary G 2
      (comm (G.grp 2)
        (comm (G.grp 2) (G.s 1 0 x₂) (G.s 1 1 y))
        ((G.grp 2).mul ((G.grp 2).inv (G.s 1 1 x₁)) (G.s 1 0 x₁))) := by
  let B := comm (G.grp 2) (G.s 1 0 x₂) (G.s 1 1 y)
  let k := (G.grp 2).mul ((G.grp 2).inv (G.s 1 1 x₁)) (G.s 1 0 x₁)
  let c := comm (G.grp 2) B k
  let Q := comm (G.grp 3) (G.s 2 1 B) (G.s 2 0 k)
  let U := (G.grp 3).mul (G.s 2 0 c) ((G.grp 3).inv Q)
  have hB0 : G.d 1 0 B = (G.grp 1).one := by
    rw [d_comm G 1 0 _ _ (by omega),
        G.ds_lt 0 0 1 y (by omega) (by omega), hy 0 (by omega),
        G.s_one 0 0 (by omega), comm_one_right]
  have hB2 : G.d 1 2 B = (G.grp 1).one := by
    rw [d_comm G 1 2 _ _ (by omega),
        G.ds_gt 0 2 0 x₂ (by omega) (by omega), hx₂ 1 (by omega),
        G.s_one 0 0 (by omega), comm_one_left]
  have hk1 : G.d 1 1 k = (G.grp 1).one := by
    rw [G.d_mul 1 1 _ _ (by omega), G.d_inv 1 1 _ (by omega),
        G.ds_eq 1 1 x₁ (by omega), G.ds_succ 1 0 x₁ (by omega),
        (G.grp 1).inv_mul]
  have _ := hx₁
  refine ⟨U, ?_, ?_⟩
  · intro i hi1 hi2
    rw [G.d_mul 2 i _ _ hi2, G.d_inv 2 i _ hi2]
    by_cases h1 : i = 1
    · subst h1
      rw [G.ds_succ 2 0 c (by omega),
          d_comm G 2 1 _ _ (by omega),
          G.ds_eq 2 1 B (by omega),
          G.ds_succ 2 0 k (by omega),
          (G.grp 2).mul_inv]
    · by_cases h2 : i = 2
      · subst h2
        have hsc : G.d 2 2 (G.s 2 0 c) = (G.grp 2).one := by
          rw [G.ds_gt 1 2 0 c (by omega) (by omega),
              d_comm G 1 1 B k (by omega), hk1, comm_one_right,
              G.s_one 1 0 (by omega)]
        have hQ2 : G.d 2 2 Q = (G.grp 2).one := by
          rw [d_comm G 2 2 _ _ (by omega),
              G.ds_gt 1 2 0 k (by omega) (by omega), hk1,
              G.s_one 1 0 (by omega), comm_one_right]
        rw [hsc, hQ2, grp_inv_one, (G.grp 2).one_mul]
      · have h3 : i = 3 := by dsimp at hi1 hi2; omega
        subst h3
        have hsc : G.d 2 3 (G.s 2 0 c) = (G.grp 2).one := by
          rw [G.ds_gt 1 3 0 c (by omega) (by omega),
              d_comm G 1 2 B k (by omega), hB2, comm_one_left,
              G.s_one 1 0 (by omega)]
        have hQ3 : G.d 2 3 Q = (G.grp 2).one := by
          rw [d_comm G 2 3 _ _ (by omega),
              G.ds_gt 1 3 1 B (by omega) (by omega), hB2,
              G.s_one 1 1 (by omega), comm_one_left]
        rw [hsc, hQ3, grp_inv_one, (G.grp 2).one_mul]
  · rw [G.d_mul 2 0 _ _ (by omega), G.d_inv 2 0 _ (by omega),
        G.ds_eq 2 0 c (by omega),
        d_comm G 2 0 _ _ (by omega),
        G.ds_lt 1 0 1 B (by omega) (by omega), hB0,
        G.s_one 1 0 (by omega), comm_one_left,
        grp_inv_one, (G.grp 2).mul_one]

private theorem samelson11_mul_left (x₁ x₂ y : G.obj 1)
    (hx₁ : IsMooreCycle G 1 x₁) (hx₂ : IsMooreCycle G 1 x₂) (hy : IsMooreCycle G 1 y) :
    Homotopic G 2
      (samelson11 G ((G.grp 1).mul x₁ x₂) y)
      ((G.grp 2).mul (samelson11 G x₁ y) (samelson11 G x₂ y)) := by
  unfold samelson11
  rw [G.s_mul 1 1 x₁ x₂ (by omega), G.s_mul 1 0 x₁ x₂ (by omega)]
  rw [left_linearity_group_id (G.grp 2)]
  let u₁ := G.s 1 1 x₁
  let u₂ := G.s 1 1 x₂
  let v₀ := G.s 1 0 y
  let w₁ := G.s 1 0 x₁
  let w₂ := G.s 1 0 x₂
  let v₁ := G.s 1 1 y
  let A₁ := conj (G.grp 2) u₁ (comm (G.grp 2) u₂ v₀)
  let S₁ := (G.grp 2).mul (comm (G.grp 2) u₁ v₀) ((G.grp 2).inv (comm (G.grp 2) w₁ v₁))
  let S₂ := (G.grp 2).mul (comm (G.grp 2) u₂ v₀) ((G.grp 2).inv (comm (G.grp 2) w₂ v₁))
  let E := comm (G.grp 2) (comm (G.grp 2) w₂ v₁) ((G.grp 2).mul ((G.grp 2).inv u₁) w₁)
  have hu₁_0 : G.d 1 0 u₁ = (G.grp 1).one := by
    rw [G.ds_lt 0 0 1 x₁ (by omega) (by omega), hx₁ 0 (by omega), G.s_one 0 0 (by omega)]
  have hA₁_0 : G.d 1 0 A₁ = (G.grp 1).one := by
    rw [d_conj G 1 0 _ _ (by omega), d_comm G 1 0 _ _ (by omega),
        G.ds_lt 0 0 1 x₂ (by omega) (by omega), hx₂ 0 (by omega),
        G.s_one 0 0 (by omega), comm_one_left, conj_one]
  have hS₁_cyc : IsMooreCycle G 2 S₁ := samelson11_isCycle G x₁ y hx₁ hy
  have hS₂_cyc : IsMooreCycle G 2 S₂ := samelson11_isCycle G x₂ y hx₂ hy
  have hE_bd : IsMooreBoundary G 2 E := error_comm_boundary G x₁ x₂ y hx₁ hx₂ hy
  have hE_cyc : IsMooreCycle G 2 E := mooreBoundary_isCycle G 1 E hE_bd
  have h1 : Homotopic G 2 (conj (G.grp 2) A₁ S₁) S₁ :=
    conj_homotopic_self G 1 A₁ S₁ hA₁_0 hS₁_cyc
  have h2 : Homotopic G 2 (conj (G.grp 2) u₁ S₂) S₂ :=
    conj_homotopic_self G 1 u₁ S₂ hu₁_0 hS₂_cyc
  have h3 : Homotopic G 2 (conj (G.grp 2) u₁ E) (G.grp 2).one := by
    apply homotopic_trans G 2 (conj_homotopic_self G 1 u₁ E hu₁_0 hE_cyc)
    unfold Homotopic
    rw [grp_inv_one, (G.grp 2).mul_one]
    exact hE_bd
  have hconj1_cyc : IsMooreCycle G 2 (conj (G.grp 2) A₁ S₁) := by
    have hbd : IsMooreBoundary G 2 (comm (G.grp 2) A₁ S₁) :=
      comm_boundary_of_d0_one G 1 A₁ S₁ hA₁_0 hS₁_cyc
    have hc : conj (G.grp 2) A₁ S₁ = (G.grp 2).mul (comm (G.grp 2) A₁ S₁) S₁ := by
      unfold comm conj
      rw [grp_inv_mul_cancel_right (G.grp 2)]
    rw [hc]
    exact mooreCycle_mul G 1 (mooreBoundary_isCycle G 1 _ hbd) hS₁_cyc
  have hconj2_cyc : IsMooreCycle G 2 (conj (G.grp 2) u₁ S₂) := by
    have hbd : IsMooreBoundary G 2 (comm (G.grp 2) u₁ S₂) :=
      comm_boundary_of_d0_one G 1 u₁ S₂ hu₁_0 hS₂_cyc
    have hc : conj (G.grp 2) u₁ S₂ = (G.grp 2).mul (comm (G.grp 2) u₁ S₂) S₂ := by
      unfold comm conj
      rw [grp_inv_mul_cancel_right (G.grp 2)]
    rw [hc]
    exact mooreCycle_mul G 1 (mooreBoundary_isCycle G 1 _ hbd) hS₂_cyc
  have h12 : Homotopic G 2
      ((G.grp 2).mul (conj (G.grp 2) A₁ S₁) (conj (G.grp 2) u₁ S₂))
      ((G.grp 2).mul S₁ S₂) :=
    homotopic_mul_cycles G 1 hconj1_cyc h1 h2
  have h123 := homotopic_mul_cycles G 1 (mooreCycle_mul G 1 hconj1_cyc hconj2_cyc) h12 h3
  rw [(G.grp 2).mul_one] at h123
  exact h123

private theorem samelson11_mul_right (x y₁ y₂ : G.obj 1)
    (hx : IsMooreCycle G 1 x) (hy₁ : IsMooreCycle G 1 y₁) (hy₂ : IsMooreCycle G 1 y₂) :
    Homotopic G 2
      (samelson11 G x ((G.grp 1).mul y₁ y₂))
      ((G.grp 2).mul (samelson11 G x y₁) (samelson11 G x y₂)) := by
  have hy12 : IsMooreCycle G 1 ((G.grp 1).mul y₁ y₂) := mooreCycle_mul G 0 hy₁ hy₂
  have h1 : Homotopic G 2 (samelson11 G x ((G.grp 1).mul y₁ y₂))
      (samelson11 G ((G.grp 1).mul y₁ y₂) x) :=
    homotopic_symm G 2 (samelson11_symm G x ((G.grp 1).mul y₁ y₂) hx hy12)
  have h2 : Homotopic G 2 (samelson11 G ((G.grp 1).mul y₁ y₂) x)
      ((G.grp 2).mul (samelson11 G y₁ x) (samelson11 G y₂ x)) :=
    samelson11_mul_left G y₁ y₂ x hy₁ hy₂ hx
  have h3 : Homotopic G 2
      ((G.grp 2).mul (samelson11 G y₁ x) (samelson11 G y₂ x))
      ((G.grp 2).mul (samelson11 G x y₁) (samelson11 G x y₂)) :=
    homotopic_mul_cycles G 1 (samelson11_isCycle G y₁ x hy₁ hx)
      (samelson11_symm G x y₁ hx hy₁) (samelson11_symm G x y₂ hx hy₂)
  exact homotopic_trans G 2 h1 (homotopic_trans G 2 h2 h3)

/-- Explicit `(2, 1)`-shuffle 3-simplex `H ∈ N_3 G` with `d_0 H = ⟨d_0 u, y⟩`. -/
private theorem samelson11_boundary_left (x y : G.obj 1)
    (hx : IsMooreBoundary G 1 x) (hy : IsMooreCycle G 1 y) :
    IsMooreBoundary G 2 (samelson11 G x y) := by
  rcases hx with ⟨u, hu, rfl⟩
  let T₁ := comm (G.grp 3) (G.s 2 2 u) (G.s 2 0 (G.s 1 0 y))
  let T₂ := comm (G.grp 3) (G.s 2 1 u) (G.s 2 2 (G.s 1 0 y))
  let T₃ := comm (G.grp 3) (G.s 2 0 u) (G.s 2 1 (G.s 1 1 y))
  let H := (G.grp 3).mul ((G.grp 3).mul T₁ ((G.grp 3).inv T₂)) T₃
  refine ⟨H, ?_, ?_⟩
  · intro i hi1 hi2
    rw [G.d_mul 2 i _ _ hi2, G.d_mul 2 i _ _ hi2, G.d_inv 2 i _ hi2]
    by_cases h1 : i = 1
    · subst h1
      have hT1 : G.d 2 1 T₁ = (G.grp 2).one := by
        rw [d_comm G 2 1 _ _ (by omega),
            G.ds_lt 1 1 2 u (by omega) (by omega),
            hu 1 (by omega) (by omega), G.s_one 1 1 (by omega), comm_one_left]
      have hT2 : G.d 2 1 T₂ = comm (G.grp 2) u (G.s 1 1 y) := by
        rw [d_comm G 2 1 _ _ (by omega),
            G.ds_eq 2 1 u (by omega),
            G.ds_lt 1 1 2 (G.s 1 0 y) (by omega) (by omega),
            G.ds_succ 1 0 y (by omega)]
      have hT3 : G.d 2 1 T₃ = comm (G.grp 2) u (G.s 1 1 y) := by
        rw [d_comm G 2 1 _ _ (by omega),
            G.ds_succ 2 0 u (by omega),
            G.ds_eq 2 1 (G.s 1 1 y) (by omega)]
      rw [hT1, hT2, hT3, (G.grp 2).one_mul, (G.grp 2).inv_mul]
    · by_cases h2 : i = 2
      · subst h2
        have hT1 : G.d 2 2 T₁ = comm (G.grp 2) u (G.s 1 0 y) := by
          rw [d_comm G 2 2 _ _ (by omega),
              G.ds_eq 2 2 u (by omega),
              G.ds_gt 1 2 0 (G.s 1 0 y) (by omega) (by omega),
              G.ds_succ 1 0 y (by omega)]
        have hT2 : G.d 2 2 T₂ = comm (G.grp 2) u (G.s 1 0 y) := by
          rw [d_comm G 2 2 _ _ (by omega),
              G.ds_succ 2 1 u (by omega),
              G.ds_eq 2 2 (G.s 1 0 y) (by omega)]
        have hT3 : G.d 2 2 T₃ = (G.grp 2).one := by
          rw [d_comm G 2 2 _ _ (by omega),
              G.ds_gt 1 2 0 u (by omega) (by omega),
              hu 1 (by omega) (by omega), G.s_one 1 0 (by omega), comm_one_left]
        rw [hT1, hT2, hT3, (G.grp 2).mul_inv, (G.grp 2).one_mul]
      · have h3 : i = 3 := by dsimp at hi1 hi2; omega
        subst h3
        have hT1 : G.d 2 3 T₁ = (G.grp 2).one := by
          rw [d_comm G 2 3 _ _ (by omega),
              G.ds_gt 1 3 0 (G.s 1 0 y) (by omega) (by omega),
              G.ds_gt 0 2 0 y (by omega) (by omega),
              hy 1 (by omega), G.s_one 0 0 (by omega), G.s_one 1 0 (by omega),
              comm_one_right]
        have hT2 : G.d 2 3 T₂ = (G.grp 2).one := by
          rw [d_comm G 2 3 _ _ (by omega),
              G.ds_gt 1 3 1 u (by omega) (by omega),
              hu 2 (by decide) (by decide), G.s_one 1 1 (by omega), comm_one_left]
        have hT3 : G.d 2 3 T₃ = (G.grp 2).one := by
          rw [d_comm G 2 3 _ _ (by omega),
              G.ds_gt 1 3 0 u (by omega) (by omega),
              hu 2 (by decide) (by decide), G.s_one 1 0 (by omega), comm_one_left]
        rw [hT1, hT2, hT3, grp_inv_one, (G.grp 2).one_mul, (G.grp 2).one_mul]
  · unfold samelson11
    rw [G.d_mul 2 0 _ _ (by omega), G.d_mul 2 0 _ _ (by omega), G.d_inv 2 0 _ (by omega)]
    have hT1 : G.d 2 0 T₁ = comm (G.grp 2) (G.s 1 1 (G.d 1 0 u)) (G.s 1 0 y) := by
      rw [d_comm G 2 0 _ _ (by omega),
          G.ds_lt 1 0 2 u (by omega) (by omega),
          G.ds_eq 2 0 (G.s 1 0 y) (by omega)]
    have hT2 : G.d 2 0 T₂ = comm (G.grp 2) (G.s 1 0 (G.d 1 0 u)) (G.s 1 1 y) := by
      rw [d_comm G 2 0 _ _ (by omega),
          G.ds_lt 1 0 1 u (by omega) (by omega),
          G.ds_lt 1 0 2 (G.s 1 0 y) (by omega) (by omega),
          G.ds_eq 1 0 y (by omega)]
    have hT3 : G.d 2 0 T₃ = (G.grp 2).one := by
      rw [d_comm G 2 0 _ _ (by omega),
          G.ds_lt 1 0 1 (G.s 1 1 y) (by omega) (by omega),
          G.ds_lt 0 0 1 y (by omega) (by omega),
          hy 0 (by omega), G.s_one 0 0 (by omega), G.s_one 1 0 (by omega),
          comm_one_right]
    rw [hT1, hT2, hT3, (G.grp 2).mul_one]

private theorem samelson11_homotopic_left (x₁ x₂ y : G.obj 1)
    (_hx₁ : IsMooreCycle G 1 x₁) (hx₂ : IsMooreCycle G 1 x₂) (hy : IsMooreCycle G 1 y)
    (hx : Homotopic G 1 x₁ x₂) :
    Homotopic G 2 (samelson11 G x₁ y) (samelson11 G x₂ y) := by
  let b := (G.grp 1).mul x₁ ((G.grp 1).inv x₂)
  have hb_bd : IsMooreBoundary G 1 b := hx
  have hb_cyc : IsMooreCycle G 1 b := mooreBoundary_isCycle G 0 b hb_bd
  have hx1_eq : x₁ = (G.grp 1).mul b x₂ := by
    dsimp [b]
    rw [(G.grp 1).mul_assoc, (G.grp 1).inv_mul, (G.grp 1).mul_one]
  rw [hx1_eq]
  have hmul := samelson11_mul_left G b x₂ y hb_cyc hx₂ hy
  have hbd2 : Homotopic G 2 (samelson11 G b y) (G.grp 2).one := by
    unfold Homotopic
    rw [grp_inv_one, (G.grp 2).mul_one]
    exact samelson11_boundary_left G b y hb_bd hy
  have h1 := homotopic_mul_cycles G 1 (samelson11_isCycle G b y hb_cyc hy)
    hbd2 (homotopic_refl G 2 (samelson11 G x₂ y))
  rw [(G.grp 2).one_mul] at h1
  exact homotopic_trans G 2 hmul h1

private theorem samelson11_homotopic (x₁ x₂ y₁ y₂ : G.obj 1)
    (hx₁ : IsMooreCycle G 1 x₁) (hx₂ : IsMooreCycle G 1 x₂)
    (hy₁ : IsMooreCycle G 1 y₁) (hy₂ : IsMooreCycle G 1 y₂)
    (hx : Homotopic G 1 x₁ x₂) (hy : Homotopic G 1 y₁ y₂) :
    Homotopic G 2 (samelson11 G x₁ y₁) (samelson11 G x₂ y₂) := by
  have hL := samelson11_homotopic_left G x₁ x₂ y₁ hx₁ hx₂ hy₁ hx
  have hR1 := homotopic_symm G 2 (samelson11_symm G x₂ y₁ hx₂ hy₁)
  have hR2 := samelson11_homotopic_left G y₁ y₂ x₂ hy₁ hy₂ hx₂ hy
  have hR3 := samelson11_symm G x₂ y₂ hx₂ hy₂
  exact homotopic_trans G 2 hL (homotopic_trans G 2 hR1 (homotopic_trans G 2 hR2 hR3))

end SimplicialLemmas

end OMA.S_mo_296479

theorem OMA.solution : type_of% @OMA.S_mo_296479.main := by
  intro G
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro m g z hg hz
    exact ⟨OMA.S_mo_296479.comm_boundary_of_d0_one G m g z hg hz,
           OMA.S_mo_296479.conj_homotopic_self G m g z hg hz⟩
  · intro m x y hx hy
    unfold OMA.S_mo_296479.Homotopic
    have heq :
        (G.grp (m + 1)).mul ((G.grp (m + 1)).mul x y)
          ((G.grp (m + 1)).inv ((G.grp (m + 1)).mul y x)) =
        OMA.S_mo_296479.comm (G.grp (m + 1)) x y := by
      unfold OMA.S_mo_296479.comm
      rw [OMA.S_mo_296479.grp_inv_mul_rev (G.grp (m + 1))]
      simp only [(G.grp (m + 1)).mul_assoc]
    rw [heq]
    exact OMA.S_mo_296479.comm_boundary_of_d0_one G m x y (hx 0 (by omega)) hy
  · intro m x
    exact OMA.S_mo_296479.homotopic_refl G m x
  · intro m x y h
    exact OMA.S_mo_296479.homotopic_symm G m h
  · intro m x y z h1 h2
    exact OMA.S_mo_296479.homotopic_trans G m h1 h2
  · intro m x₁ x₂ y₁ y₂ hx₁ _ _ _ hx hy
    exact OMA.S_mo_296479.homotopic_mul_cycles G m hx₁ hx hy
  · intro x y hx hy
    exact OMA.S_mo_296479.samelson11_isCycle G x y hx hy
  · intro x y hx hy
    exact OMA.S_mo_296479.samelson11_symm G x y hx hy
  · intro x₁ x₂ y hx₁ hx₂ hy
    exact OMA.S_mo_296479.samelson11_mul_left G x₁ x₂ y hx₁ hx₂ hy
  · intro x y₁ y₂ hx hy₁ hy₂
    exact OMA.S_mo_296479.samelson11_mul_right G x y₁ y₂ hx hy₁ hy₂
  · intro x y hx hy
    exact OMA.S_mo_296479.samelson11_boundary_left G x y hx hy
  · intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hx hy
    exact OMA.S_mo_296479.samelson11_homotopic G x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hx hy
