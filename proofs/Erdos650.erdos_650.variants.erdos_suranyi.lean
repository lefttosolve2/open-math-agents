import FormalConjectures.ErdosProblems.«650»

/-! Following the previous proof on main, mapping each `a ∈ A` to its first two multiples `(u(a), v(a))` in `(x, x + 2N)` (with `v(N) = u(N)`)
is injective, so `m ≤ |u(A)| * |v(A)|` and hence `max(|u(A)|, |v(A)|) ≥ ⌈√m⌉`.
Choose the larger image first, then lift one embedding to its preimages in A. -/

open Finset

theorem OMA.solution : type_of% @Erdos650.erdos_650.variants.erdos_suranyi := by
  classical
  intro m
  let k := ⌈Real.sqrt m⌉₊
  apply (Nat.le_ceil _).trans; norm_cast; unfold Erdos650.f
  refine le_csSup ⟨m, fun r hr => ?_⟩ fun N A hA hcard x hx => ?_
  · obtain ⟨a, _, ha, _, hA, _⟩ := hr m (Icc 1 m) (fun _ h => h) (by simp) 1 le_rfl
    simpa using Fintype.card_le_of_injective (fun i => (⟨a i, hA i⟩ : ↥(Icc 1 m)))
      fun _ _ h => ha (Subtype.mk.inj h)
  · let u (a : ℕ) := a * (⌊x⌋₊ / a) + a
    let v (a : ℕ) := if a = N then u a else u a + a
    have hub {a} (ha : a ∈ A) : x < u a ∧ (u a : ℝ) ≤ x + a := by
      have hp := (mem_Icc.mp (hA ha)).1
      have := Nat.mod_add_div ⌊x⌋₊ a; have := Nat.mod_lt ⌊x⌋₊ hp
      have h1 : (⌊x⌋₊ + 1 : ℝ) ≤ u a := by exact_mod_cast (by dsimp [u]; omega : ⌊x⌋₊ + 1 ≤ u a)
      have h2 : (u a : ℝ) ≤ ⌊x⌋₊ + a := by exact_mod_cast (by dsimp [u]; omega : u a ≤ ⌊x⌋₊ + a)
      exact ⟨(Nat.lt_floor_add_one x).trans_le h1,
        h2.trans (by linarith [Nat.floor_le (by linarith : 0 ≤ x)])⟩
    have hcount : m ≤ (A.image u).card * (A.image v).card := by
      rw [← hcard, ← card_product]
      refine card_le_card_of_injOn (fun a => (u a, v a))
        (fun a ha => mem_product.2 ⟨mem_image_of_mem u ha, mem_image_of_mem v ha⟩) fun a ha b hb he => ?_
      have hu : u a = u b := congrArg Prod.fst he
      have hv : v a = v b := congrArg Prod.snd he
      have := (mem_Icc.mp (hA ha)).1; have := (mem_Icc.mp (hA hb)).1
      dsimp [v] at hv; split_ifs at hv <;> omega
    obtain ⟨g, hg, hbig⟩ : ∃ g, (g = u ∨ g = v) ∧ m ≤ (A.image g).card ^ 2 := by
      rcases le_total (A.image u).card (A.image v).card with h | h
      · exact ⟨v, .inr rfl, hcount.trans (by simpa [sq] using Nat.mul_le_mul_right _ h)⟩
      · exact ⟨u, .inl rfl, hcount.trans (by simpa [sq] using Nat.mul_le_mul_left _ h)⟩
    have hk : k ≤ (A.image g).card :=
      Nat.ceil_le.2 ((Real.sqrt_le_left (by positivity)).2 (by exact_mod_cast hbig))
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin k) (s := A.image g) (by simpa using hk)
    choose a ha hab using fun i => mem_image.mp (he (Set.mem_range_self i))
    have alt {b} (hb : b ∈ A) : g b = u b ∨ g b = u b + b ∧ b < N := by
      have := (mem_Icc.mp (hA hb)).2
      grind
    refine ⟨a, e, fun i j hij => e.injective (by rw [← hab i, ← hab j, hij]), e.injective, ha, ?_, ?_⟩
    · intro i
      have ⟨h1, h2⟩ := hub (ha i)
      have ⟨hp, hl⟩ := mem_Icc.mp (hA (ha i))
      have hp' : (0 : ℝ) < a i := by exact_mod_cast hp
      rw [← hab i]
      rcases alt (ha i) with h | ⟨h, l⟩
      · rw [h]
        exact ⟨h1, by linarith [show (a i : ℝ) ≤ N by exact_mod_cast hl]⟩
      · rw [h]
        push_cast
        constructor <;> linarith [show (a i : ℝ) < N by exact_mod_cast l]
    · intro i
      have d : a i ∣ u (a i) := dvd_add (dvd_mul_right _ _) dvd_rfl
      rw [← hab i]
      rcases alt (ha i) with h | ⟨h, _⟩ <;> rw [h]
      exacts [d, dvd_add d dvd_rfl]
