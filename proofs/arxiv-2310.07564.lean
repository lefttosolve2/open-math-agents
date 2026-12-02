import OMAStatements.S_arxiv_2310_07564
import Mathlib

open OMA.S_arxiv_2310_07564

/-! Proof: the signed coordinate permutations `σ_{k,b} x = ±(x ∘ swap o k)` are involutive
isometries of `ℤ^d` that preserve self-avoiding walks and send `e_o` to `±e_k`; every unit vector of
`ℤ^d` is one of these `2d` images, so the walks split as `(Fin d × Bool) × K_(0,e_o)`. -/

private def sg (b : Bool) : ℤ := if b then -1 else 1

private theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

private def sig {d : ℕ} (o k : Fin d) (b : Bool) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun j => sg b * x (Equiv.swap o k j)

private theorem sig_sig {d : ℕ} (o k : Fin d) (b : Bool) (x : Fin d → ℤ) :
    sig o k b (sig o k b x) = x := by
  funext j
  simp only [sig, Equiv.swap_apply_self]
  rw [← mul_assoc, sg_sq, one_mul]

private theorem sig_inj {d : ℕ} (o k : Fin d) (b : Bool) : Function.Injective (sig o k b) :=
  Function.LeftInverse.injective (sig_sig o k b)

private theorem sig_saw {d N : ℕ} (o k : Fin d) (b : Bool) {w : Fin (N + 1) → Fin d → ℤ}
    (h : IsSAW d N w) : IsSAW d N (fun i => sig o k b (w i)) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, fun i => ?_, fun i j hij => h2 (sig_inj o k b hij)⟩
  · funext j; simp [sig, h0]
  · have e : ∀ j, (sig o k b (w i.succ) j - sig o k b (w i.castSucc) j) ^ 2 =
        (fun m => (w i.succ m - w i.castSucc m) ^ 2) (Equiv.swap o k j) := by
      intro j
      simp only [sig]
      have := sg_sq b
      linear_combination ((w i.succ (Equiv.swap o k j) - w i.castSucc (Equiv.swap o k j)) ^ 2) * this
    simp only [e]
    rw [Equiv.sum_comp (Equiv.swap o k) (fun m => (w i.succ m - w i.castSucc m) ^ 2)]
    exact h1 i

private theorem unit_eq {d : ℕ} (o : Fin d) (g : Fin d → ℤ) (hg : ∑ j, g j ^ 2 = 1) :
    ∃ k b, g = sig o k b (Pi.single o 1) := by
  have hex : ∃ k, g k ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at hg
  obtain ⟨k, hk⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => g j ^ 2) (Finset.mem_univ k)
  rw [hg] at hsplit
  have hpos : 1 ≤ g k ^ 2 := by
    have : 0 < g k ^ 2 := by positivity
    omega
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, g j ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hk1 : g k ^ 2 = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase k, g j ^ 2 = 0 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at hrest
  have hk2 : g k = 1 ∨ g k = -1 := by
    have : (g k - 1) * (g k + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  refine ⟨k, decide (g k = -1), ?_⟩
  funext m
  simp only [sig]
  by_cases hm : m = k
  · subst hm
    rcases hk2 with h | h <;> simp [h, sg]
  · have : g m = 0 := by
      have := hrest m (Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [this]
    have : Equiv.swap o k m ≠ o := by
      intro h
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
      exact hm h
    simp [Pi.single_apply, this]

private theorem sig_e_inj {d : ℕ} (o k k' : Fin d) (b b' : Bool)
    (h : sig o k b (Pi.single o 1) = sig o k' b' (Pi.single o 1)) : k = k' ∧ b = b' := by
  have e := congrFun h k
  simp only [sig, Equiv.swap_apply_right, Pi.single_eq_same, mul_one] at e
  by_cases hk : k = k'
  · subst hk
    simp only [Equiv.swap_apply_right, Pi.single_eq_same, mul_one] at e
    refine ⟨rfl, ?_⟩
    cases b <;> cases b' <;> simp_all [sg]
  · have : Equiv.swap o k' k ≠ o := by
      intro h'
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h'
      exact hk h'
    simp [this] at e
    cases b <;> simp [sg] at e

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_07564.main := by
  intro d N hd hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set o : Fin d := ⟨0, hd⟩
  -- the first point of a walk is a unit vector
  have first : ∀ w, IsSAW d (M + 1) w → ∑ j, w 1 j ^ 2 = 1 := by
    intro w ⟨h0, h1, _⟩
    have := h1 0
    simpa [h0] using this
  have himg : ∀ k b, firstStepWalks d (M + 1) (sig o k b (Pi.single o 1)) =
      (fun w i => sig o k b (w i)) '' firstStepWalks d (M + 1) (Pi.single o 1) := by
    intro k b
    ext w
    constructor
    · rintro ⟨hw, h1⟩
      refine ⟨fun i => sig o k b (w i), ⟨sig_saw o k b hw, ?_⟩, ?_⟩
      · simp only [h1, sig_sig]
      · funext i; simp [sig_sig]
    · rintro ⟨v, ⟨hv, h1⟩, rfl⟩
      exact ⟨sig_saw o k b hv, by simp only [h1]⟩
  have hinj : ∀ k b, Function.Injective (fun (w : Fin (M + 2) → Fin d → ℤ) i => sig o k b (w i)) := by
    intro k b w w' h
    funext i
    exact sig_inj o k b (congrFun h i)
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨k, b, rfl⟩ := unit_eq o g hg
    rw [himg, Set.ncard_image_of_injective _ (hinj k b)]
  · have hset : {w : Fin (M + 2) → Fin d → ℤ | IsSAW d (M + 1) w} =
        (fun p : (Fin d × Bool) × (Fin (M + 2) → Fin d → ℤ) => fun i => sig o p.1.1 p.1.2 (p.2 i)) ''
          (Set.univ ×ˢ firstStepWalks d (M + 1) (Pi.single o 1)) := by
      ext w
      constructor
      · intro hw
        obtain ⟨k, b, hkb⟩ := unit_eq o (w 1) (first w hw)
        refine ⟨((k, b), fun i => sig o k b (w i)), ⟨Set.mem_univ _, sig_saw o k b hw, ?_⟩, ?_⟩
        · simp only [hkb, sig_sig]
        · funext i; simp [sig_sig]
      · rintro ⟨⟨⟨k, b⟩, v⟩, ⟨-, hv, -⟩, rfl⟩
        exact sig_saw o k b hv
    rw [hset, Set.InjOn.ncard_image, Set.ncard_prod, Set.ncard_univ]
    · rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
    · rintro ⟨⟨k, b⟩, v⟩ ⟨-, hv, hv1⟩ ⟨⟨k', b'⟩, v'⟩ ⟨-, hv', hv1'⟩ h
      have h1 := congrFun h 1
      simp only at h1 hv1 hv1'
      rw [hv1, hv1'] at h1
      obtain ⟨rfl, rfl⟩ := sig_e_inj o k k' b b' h1
      have := hinj k b h
      simp_all
