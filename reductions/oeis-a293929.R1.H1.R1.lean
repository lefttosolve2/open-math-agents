import OMAReductions.R_oeis_a293929_R1

-- Credit: @billylubanski
namespace OMA.R_oeis_a293929_R1_H1_R1
open OMA.S_oeis_a293929

/-- A path criterion for the first state at the cap in the Bellman
recurrence. Follow the predecessor to a digit by single cuts. No cut
may have a suffix made entirely of nines. Neither a digital-root
condition nor a prescribed ending digit is assumed. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ → ℕ, (∀ x, d x ≤ n) →
    (∀ x < 10, d x = 0) →
    (∀ x y k, Step x y k → d x ≤ k + d y) →
    (∀ x ≥ 10, d x < n → ∃ y k, Step x y k ∧ k + d y ≤ d x) →
    ∀ x, d x = n → (∀ t < x, d t < n) →
    ∃ r < n, ∃ z e : ℕ → ℕ, z 0 + 1 = x ∧ z r < 10 ∧
      ∀ i < r, 0 < e i ∧ 10 ^ e i ≤ z i ∧
        z i % 10 ^ e i + 1 < 10 ^ e i ∧
        z (i+1) = z i / 10 ^ e i + z i % 10 ^ e i

/-- The recurrence has a solution at each cap. It must account for
all simultaneous splits, irrespective of how the certificate in H1
uses single cuts. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ d : ℕ → ℕ, (∀ x, d x ≤ n) ∧
    (∀ x < 10, d x = 0) ∧
    (∀ x y k, Step x y k → d x ≤ k + d y) ∧
    (∀ x ≥ 10, d x < n → ∃ y k, Step x y k ∧ k + d y ≤ d x)

section

theorem prepend {x y k m : ℕ} (hs : Step x y k) (hc : CollapsesWith y m) :
    CollapsesWith x (k+m) := by
  obtain ⟨r,z,b,hz,ht,he,hcost⟩ := hc
  let w : ℕ → ℕ := fun i => Nat.casesOn i x z
  let c : ℕ → ℕ := fun i => Nat.casesOn i k b
  refine ⟨r+1,w,c,rfl,ht,?_,?_⟩
  · rintro (_|i) hi
    · change Step x (z 0) k
      rwa [hz]
    · exact he i (by omega)
  · rw [Finset.sum_range_succ']
    change (∑ i ∈ Finset.range r, b i) + k ≤ k + m
    omega

/-- The local lower and upper inequalities pin down exactly which
states cannot collapse with the given budget. -/
theorem capped_spec {n : ℕ} (d : ℕ → ℕ) (hcap : ∀ x, d x ≤ n)
    (hz : ∀ x < 10, d x = 0) (hs : ∀ x y k, Step x y k → d x ≤ k + d y)
    (ht : ∀ x ≥ 10, d x < n → ∃ y k, Step x y k ∧ k + d y ≤ d x) (x : ℕ) :
    d x = n ↔ ∀ m < n, ¬ CollapsesWith x m := by
  constructor
  · rintro h m hm ⟨r,z,b,h0,hend,hstep,hcost⟩
    have htel (i : ℕ) (hi : i ≤ r) :
        d (z 0) ≤ (∑ j ∈ Finset.range i, b j) + d (z i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Finset.sum_range_succ]
        have := hs _ _ _ (hstep i hi)
        specialize ih (by omega)
        omega
    have he := htel r le_rfl
    rw [h0, h, hz _ hend] at he
    omega
  · intro hard
    have path : ∀ a, ∀ y, d y = a → a < n → CollapsesWith y a := by
      intro a
      induction a using Nat.strong_induction_on with
      | h a ih =>
        intro y hy ha
        by_cases h : y < 10
        · exact ⟨0, fun _ => y, fun _ => 0, rfl, h, by simp, by simp⟩
        obtain ⟨w,k,hw,hle⟩ := ht y (by omega) (by omega)
        have hp := hw.1
        have he : k + d w = a := by have := hs _ _ _ hw; omega
        have hcw := ih (d w) (by omega) w rfl (by omega)
        rw [← he]
        exact prepend hw hcw
    exact (hcap x).antisymm (le_of_not_gt fun hl => hard _ hl (path _ x rfl hl))

/-- A cut specified by an arithmetic suffix width is a legal two-block step. -/
theorem split_decimal (x e : ℕ) (he : 0 < e) (hx : 10^e ≤ x) :
    Step x (x / 10^e + x % 10^e) 1 := by
  let l := Nat.digits 10 x
  have hl : e < l.length := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mpr hx
  refine ⟨le_rfl, [(l.drop e).reverse,(l.take e).reverse], ?_, ?_, rfl, ?_⟩
  · simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.reverse_append] using congrArg List.reverse (List.take_append_drop e l)
  · have hd : (l.drop e).reverse ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_reverse, List.length_drop, List.length_nil] at this
      omega
    have ht : (l.take e).reverse ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_reverse, List.length_take, List.length_nil] at this
      omega
    simpa using And.intro hd ht
  · rw [Nat.self_div_pow_eq_ofDigits_drop e x (by decide : 2 ≤ 10),
        Nat.self_mod_pow_eq_ofDigits_take e x (by decide : 2 ≤ 10)]
    simp [l]

/-- Incrementing a suffix below its maximum leaves the prefix alone. -/
theorem increment_step (w e : ℕ) (he : 0 < e) (hw : 10^e ≤ w)
    (safe : w % 10^e + 1 < 10^e) :
    Step (w+1) (w / 10^e + w % 10^e + 1) 1 := by
  have heq : w+1 = (w % 10^e + 1) + 10^e * (w / 10^e) := by
    have := Nat.mod_add_div w (10^e)
    omega
  have hd : (w+1) / 10^e = w / 10^e := by
    rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt safe, zero_add]
  have hm : (w+1) % 10^e = w % 10^e + 1 := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt safe]
  have hs := split_decimal (w+1) e he (by omega)
  rwa [hd, hm, ← Nat.add_assoc] at hs

theorem cut_mod (w e : ℕ) : w ≡ w / 10^e + w % 10^e [MOD 9] := by
  have hp : 10^e ≡ 1 [MOD 9] := by simpa using (show 10 ≡ 1 [MOD 9] by decide).pow e
  have hm := (hp.mul_right (w / 10^e)).add (Nat.ModEq.refl (n := 9) (w % 10^e))
  rw [Nat.add_comm, Nat.mod_add_div, one_mul] at hm
  exact hm

end

theorem main : H1 → H2 → OMA.R_oeis_a293929_R1.H1 := by
  intro hpath hbell n hn hex
  obtain ⟨d, hcap, hz, hs, ht⟩ := hbell n
  have spec := capped_spec d hcap hz hs ht
  have hard : d (a n) = n := (spec _).mpr
    (@Nat.sInf_mem {x : ℕ | ∀ m < n, ¬ CollapsesWith x m} hex)
  have first (t : ℕ) (hlt : t < a n) : d t < n := by
    by_contra! hh
    have he := (spec t).mp ((hcap t).antisymm hh)
    exact hlt.not_ge (Nat.sInf_le (show t ∈ {x : ℕ | ∀ m < n, ¬ CollapsesWith x m} from he))
  obtain ⟨r,hr,z,e,h0,hend,hcut⟩ := hpath n hn d hcap hz hs ht _ hard first
  have lift (i : ℕ) (hi : i ≤ r) : n ≤ i + d (z i + 1) ∧ z 0 ≡ z i [MOD 9] := by
    induction i with
    | zero => exact ⟨by rw [h0,hard,zero_add], Nat.ModEq.refl _⟩
    | succ i ih =>
      obtain ⟨hcost, hmod⟩ := ih (by omega)
      obtain ⟨he, hw, safe, eq⟩ := hcut i hi
      have h := hs _ _ _ (increment_step _ _ he hw safe)
      rw [eq]
      exact ⟨by omega, hmod.trans (cut_mod _ _)⟩
  obtain ⟨hcost,hmod⟩ := lift r le_rfl
  have h9 : z r = 9 := by
    by_contra h
    rw [hz _ (by omega : z r + 1 < 10)] at hcost
    omega
  rw [h9] at hmod
  rw [← h0, Nat.add_mod, (show z 0 % 9 = 9 % 9 from hmod)]

end OMA.R_oeis_a293929_R1_H1_R1
