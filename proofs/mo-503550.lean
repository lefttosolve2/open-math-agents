import OMAStatements.S_mo_503550


namespace OMA.X_mo_503550
open OMA.S_mo_503550 Filter

def D (α : Equiv.Perm ℕ) (x : ℕ) : ℕ := (Finset.range (x + 1)).sup α
def E (α : Equiv.Perm ℕ) (y : ℕ) : ℕ := (Finset.range (y + 1)).sup α.symm
def H (α : Equiv.Perm ℕ) (x : ℕ) : ℕ := E α (D α x)

theorem D_mono (α : Equiv.Perm ℕ) : Monotone (D α) := fun _ _ h =>
  Finset.sup_mono (Finset.range_subset_range.2 (by omega))

theorem E_mono (α : Equiv.Perm ℕ) : Monotone (E α) := fun _ _ h =>
  Finset.sup_mono (Finset.range_subset_range.2 (by omega))

theorem H_mono (α : Equiv.Perm ℕ) : Monotone (H α) := fun x y h => E_mono α (D_mono α h)

theorem key (α : Equiv.Perm ℕ) {p q : ℕ} (h : α q < α p) : q ≤ H α p := by
  have h1 : α q ≤ D α p :=
    le_trans h.le (Finset.le_sup (f := α) (Finset.mem_range.2 (Nat.lt_succ_self p)))
  have h2 : α.symm (α q) ≤ E α (D α p) :=
    Finset.le_sup (f := α.symm) (Finset.mem_range.2 (Nat.lt_succ_of_le h1))
  simp only [Equiv.symm_apply_apply] at h2
  exact h2

theorem pat_mono (α : Equiv.Perm ℕ) (U : Set ℕ) (m n : ℕ)
    (h : α (Nat.nth (· ∈ U) m) ≤ α (Nat.nth (· ∈ U) n)) : pattern α U m ≤ pattern α U n := by
  unfold pattern
  apply Set.ncard_le_ncard
  · intro x hx; exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩
  · exact (Set.finite_Iio _).subset Set.inter_subset_right

def G (g : ℕ → ℕ) (x : ℕ) : ℕ := max x ((Finset.range (x + 1)).sup g)

theorem G_mono (g : ℕ → ℕ) : Monotone (G g) := fun x y h =>
  max_le_max h (Finset.sup_mono (Finset.range_subset_range.2 (by omega)))

theorem le_G_self (g : ℕ → ℕ) (x : ℕ) : x ≤ G g x := le_max_left _ _

theorem g_le_G (g : ℕ → ℕ) (x : ℕ) : g x ≤ G g x :=
  le_trans (Finset.le_sup (f := g) (Finset.mem_range.2 (Nat.lt_succ_self x))) (le_max_right _ _)

def c (g : ℕ → ℕ) (k : ℕ) : ℕ := (G g)^[k] k + 2 * k + 1
def d (g : ℕ → ℕ) (k : ℕ) : ℕ := c g (k + 1) + 1

theorem c_step (g : ℕ → ℕ) (k : ℕ) : c g k + 2 ≤ c g (k + 1) := by
  have : (G g)^[k] k ≤ (G g)^[k + 1] (k + 1) := by
    rw [Function.iterate_succ_apply]
    exact (G_mono g).iterate k (le_trans (Nat.le_succ k) (le_G_self g (k + 1)))
  unfold c; omega

theorem c_strictMono (g : ℕ → ℕ) : StrictMono (c g) :=
  strictMono_nat_of_lt_succ (fun k => by have := c_step g k; omega)

theorem c_ne_d (g : ℕ → ℕ) (j k : ℕ) : c g j ≠ d g k := by
  intro h; unfold d at h
  rcases Nat.lt_or_ge j (k + 2) with hj | hj
  · have : c g j ≤ c g (k + 1) := (c_strictMono g).monotone (by omega)
    omega
  · have h1 : c g (k + 1 + 1) ≤ c g j := (c_strictMono g).monotone (by omega)
    have := c_step g (k + 1)
    omega

theorem d_inj (g : ℕ → ℕ) {a b : ℕ} (h : d g a = d g b) : a = b := by
  unfold d at h
  have := (c_strictMono g).injective (show c g (a + 1) = c g (b + 1) by omega)
  omega

open Classical in
noncomputable def f (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : ∃ k, c g k = n then d g (Nat.find h)
  else if h2 : ∃ k, d g k = n then c g (Nat.find h2) else n

theorem f_c (g : ℕ → ℕ) (k : ℕ) : f g (c g k) = d g k := by
  have h : ∃ j, c g j = c g k := ⟨k, rfl⟩
  rw [f, dif_pos h]
  congr 1
  exact (c_strictMono g).injective (Nat.find_spec h)

theorem f_d (g : ℕ → ℕ) (k : ℕ) : f g (d g k) = c g k := by
  have h : ¬ ∃ j, c g j = d g k := fun ⟨j, hj⟩ => c_ne_d g j k hj
  have h2 : ∃ j, d g j = d g k := ⟨k, rfl⟩
  rw [f, dif_neg h, dif_pos h2]
  congr 1
  exact d_inj g (Nat.find_spec h2)

theorem f_other (g : ℕ → ℕ) (n : ℕ) (h1 : ¬ ∃ k, c g k = n) (h2 : ¬ ∃ k, d g k = n) :
    f g n = n := by
  rw [f, dif_neg h1, dif_neg h2]

theorem f_invol (g : ℕ → ℕ) : Function.Involutive (f g) := by
  intro n
  by_cases h1 : ∃ k, c g k = n
  · obtain ⟨k, rfl⟩ := h1; rw [f_c, f_d]
  · by_cases h2 : ∃ k, d g k = n
    · obtain ⟨k, rfl⟩ := h2; rw [f_d, f_c]
    · rw [f_other g n h1 h2, f_other g n h1 h2]

noncomputable def bperm (g : ℕ → ℕ) : Equiv.Perm ℕ := (f_invol g).toPerm (f g)

theorem no_bound (A : Set (Equiv.Perm ℕ))
    (hA : ∀ b : Equiv.Perm ℕ, ∃ α ∈ A, ∃ U : Set ℕ, U.Infinite ∧ ∀ n, b n = pattern α U n) :
    ¬ ∃ g : ℕ → ℕ, ∀ φ ∈ Set.range (fun α : A => H α.1), ∀ᶠ n in atTop, φ n ≤ g n := by
  rintro ⟨g, hg⟩
  obtain ⟨α, hα, U, hU, hb⟩ := hA (bperm g)
  have hdom := hg (H α) ⟨⟨α, hα⟩, rfl⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 hdom
  have umono : StrictMono (Nat.nth (· ∈ U)) := Nat.nth_strictMono hU
  have step : ∀ k, Nat.nth (· ∈ U) (c g (k + 1)) ≤ H α (Nat.nth (· ∈ U) (c g k)) := by
    intro k
    have hb1 : bperm g (d g k) < bperm g (c g k) := by
      simp only [bperm, Function.Involutive.coe_toPerm, f_c, f_d]
      have := c_step g k
      unfold d; omega
    have hlt : α (Nat.nth (· ∈ U) (d g k)) < α (Nat.nth (· ∈ U) (c g k)) := by
      by_contra hcon
      push Not at hcon
      have := pat_mono α U _ _ hcon
      rw [← hb, ← hb] at this
      omega
    have h1 := key α hlt
    have h2 : Nat.nth (· ∈ U) (c g (k + 1)) ≤ Nat.nth (· ∈ U) (d g k) :=
      umono.monotone (by unfold d; omega)
    omega
  have iter : ∀ k, Nat.nth (· ∈ U) (c g k) ≤ (H α)^[k] (Nat.nth (· ∈ U) (c g 0)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (step k) (H_mono α ih)
  have Gself : ∀ k x, x ≤ (G g)^[k] x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact le_trans (ih x) (le_G_self g _)
  have HG : ∀ k x, M ≤ x → (H α)^[k] x ≤ (G g)^[k] x := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact le_trans (H_mono α (ih x hx))
        (le_trans (hM _ (le_trans hx (Gself k x))) (g_le_G g _))
  set X := max (Nat.nth (· ∈ U) (c g 0)) M with hX
  have e1 := iter X
  have e2 : (H α)^[X] (Nat.nth (· ∈ U) (c g 0)) ≤ (H α)^[X] X :=
    (H_mono α).iterate X (le_max_left _ _)
  have e3 := HG X X (le_max_right _ _)
  have e4 : c g X ≤ Nat.nth (· ∈ U) (c g X) := umono.id_le _
  have e5 : (G g)^[X] X < c g X := by unfold c; omega
  omega

theorem main' : frakB ≤ frakO := by
  unfold frakO
  apply le_csInf
  · refine ⟨_, Set.univ, rfl, fun b => ⟨b, Set.mem_univ _, Set.univ, Set.infinite_univ,
      fun n => ?_⟩⟩
    unfold pattern
    rw [Set.image_univ, Equiv.range_eq_univ, Set.univ_inter]
    have e : Nat.nth (· ∈ (Set.univ : Set ℕ)) n = n := by
      simp only [Set.mem_univ]; exact Nat.nth_true n
    rw [e, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  · rintro κ ⟨A, rfl, hA⟩
    unfold frakB
    refine le_trans (csInf_le' ?_) (Cardinal.mk_range_le (f := fun α : A => H α.1))
    exact ⟨_, rfl, no_bound A hA⟩

end OMA.X_mo_503550

theorem OMA.solution : type_of% @OMA.S_mo_503550.main := by
  exact OMA.X_mo_503550.main'
