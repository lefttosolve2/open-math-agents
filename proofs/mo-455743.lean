import OMAStatements.S_mo_455743
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic

open OMA.S_mo_455743

namespace OMA.P_mo_455743

lemma liftHom {A : Type} [CommRing A] {k : Int} {d : A → A}
    (hd : IsKDeriv k d) : IsRingHom (fun a => a + (k : A) * d a) := by
  obtain ⟨hone, hadd, hmul⟩ := hd
  refine ⟨?_, ?_, ?_⟩
  · change 1 + (k : A) * d 1 = 1
    simp [hone]
  · intro a b
    change a + b + (k : A) * d (a + b) = (a + (k : A) * d a) + (b + (k : A) * d b)
    rw [hadd]
    ring
  · intro a b
    change a * b + (k : A) * d (a * b) = (a + (k : A) * d a) * (b + (k : A) * d b)
    rw [hmul]
    ring

lemma fromHom {A : Type} [CommRing A] (k : Int)
    (hfree : ∀ x : A, (k : A) * x = 0 → x = 0) (φ b : A → A)
    (hφ : IsRingHom φ) (hb : ∀ a, φ a - a = (k : A) * b a) :
    IsKDeriv k b ∧ ∀ d : A → A, (∀ a, φ a = a + (k : A) * d a) → d = b := by
  obtain ⟨hone, hadd, hmul⟩ := hφ
  have he (a : A) : φ a = a + (k : A) * b a := by rw [← hb]; abel
  have hinj : Function.Injective (fun x : A => (k : A) * x) := by
    intro x y h
    change (k : A) * x = (k : A) * y at h
    exact sub_eq_zero.mp (hfree (x - y) (by rw [mul_sub, h, sub_self]))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply hinj
    change (k : A) * b 1 = (k : A) * 0
    rw [← hb, hone, sub_self, mul_zero]
  · intro a c
    apply hinj
    change (k : A) * b (a + c) = (k : A) * (b a + b c)
    rw [← hb, hadd, he a, he c]
    ring
  · intro a c
    apply hinj
    change (k : A) * b (a * c) = (k : A) * (a * b c + c * b a + (k : A) * (b a * b c))
    rw [← hb, hmul, he a, he c]
    ring
  · intro d hd
    funext a
    exact hinj (add_left_cancel ((hd a).symm.trans (he a)))

lemma obstruction (k : Int) (hk : k ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (d : A → A),
      IsKDeriv k d ∧ ¬ IsKDeriv k (fun a => d a + d a) := by
  have hq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  let φ : ℚ × ℚ → ℚ × ℚ := fun a => (a.2, a.1)
  let d : ℚ × ℚ → ℚ × ℚ := fun a => ((a.2 - a.1) / (k : ℚ), (a.1 - a.2) / (k : ℚ))
  have hdiff (a : ℚ × ℚ) : φ a - a = (k : ℚ × ℚ) * d a := by
    apply Prod.ext
    · change a.2 - a.1 = (k : ℚ) * ((a.2 - a.1) / (k : ℚ))
      field_simp
    · change a.1 - a.2 = (k : ℚ) * ((a.1 - a.2) / (k : ℚ))
      field_simp
  have hfree (x : ℚ × ℚ) (hx : (k : ℚ × ℚ) * x = 0) : x = 0 := by
    apply Prod.ext
    · exact (mul_eq_zero.mp (congrArg Prod.fst hx)).resolve_left hq
    · exact (mul_eq_zero.mp (congrArg Prod.snd hx)).resolve_left hq
  have hφ : IsRingHom φ := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨ℚ × ℚ, inferInstance, d, (fromHom k hfree φ d hφ hdiff).1, ?_⟩
  intro h
  let F : ℚ × ℚ → ℚ × ℚ := fun a => a + (k : ℚ × ℚ) * (d a + d a)
  have hF (a : ℚ × ℚ) : F a = φ a + φ a - a := by
    dsimp only [F]
    rw [mul_add, ← hdiff]
    abel
  let e : ℚ × ℚ := (1, 0)
  have he : e * e = e := by ext <;> norm_num [e]
  have hf := (liftHom h).2.2 e e
  change F (e * e) = F e * F e at hf
  rw [he, hF] at hf
  have hbad := congrArg Prod.fst hf
  change (0 : ℚ) + 0 - 1 = (0 + 0 - 1) * (0 + 0 - 1) at hbad
  norm_num at hbad

end OMA.P_mo_455743

open OMA.P_mo_455743

theorem OMA.solution : type_of% @OMA.S_mo_455743.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, fun A _ => @fromHom A _⟩, ⟨?_, obstruction⟩⟩
  · intro R A _ _ k f hf hs
    let g : R →+* A := ⟨⟨⟨f, hf.1⟩, hf.2.2⟩, by
      have h := hf.2.1 0 0
      rw [zero_add] at h
      exact (add_left_cancel (h.symm.trans (add_zero (f 0)).symm)), hf.2.1⟩
    constructor
    · intro h a b ha hb
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      obtain ⟨u, hu⟩ := hs x
      obtain ⟨v, hv⟩ := hs y
      have ha' : f (a - (k : R) * u) = 0 := by
        change g (a - (k : R) * u) = 0
        rw [map_sub, map_mul, map_intCast]
        change f a - (k : A) * f u = 0
        rw [hx, hu, sub_self]
      have hb' : f (b - (k : R) * v) = 0 := by
        change g (b - (k : R) * v) = 0
        rw [map_sub, map_mul, map_intCast]
        change f b - (k : A) * f v = 0
        rw [hy, hv, sub_self]
      obtain ⟨w, hw⟩ := h _ _ ha' hb'
      refine ⟨w + a * v + u * b - (k : R) * u * v, ?_⟩
      linear_combination hw
    · intro h a b ha hb
      exact h a b ⟨0, by simp [ha]⟩ ⟨0, by simp [hb]⟩
  · intro R A _ _ k f hf h r s a hrs ha
    have hz : f (r - s) = 0 := by
      have h' := hf.2.1 (r - s) s
      rw [sub_add_cancel, hrs] at h'
      exact add_right_cancel (h'.symm.trans (zero_add (f s)).symm)
    simpa only [sub_mul] using h (r - s) a hz ha
  · intro k hk
    refine ⟨?_, Int.emod_self, by omega, ?_⟩
    · intro a b ha _
      obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero ha
      exact ⟨u * b, by rw [hu, mul_assoc]⟩
    · intro a _ ha
      exact (mul_eq_zero.mp ha).elim id id
  · intro A _ k
    refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
    · intro p q r
      apply Prod.ext <;> dsimp [sqModMul] <;> ring
    · intro p q
      apply Prod.ext <;> dsimp [sqModMul] <;> ring
    · intro p
      apply Prod.ext <;> simp [sqModMul]
    · intro p q r
      apply Prod.ext <;> dsimp [sqModMul, sqModAdd] <;> ring
    · intro p q hp hq
      exact ⟨(0, p.2 * q.2), by simp [sqModMul, hp, hq]⟩
  · intro A _ k d
    constructor
    · rintro ⟨h1, ha, hm⟩
      refine ⟨h1, fun a b => congrArg Prod.snd (ha a b), ?_⟩
      intro a b
      simpa [sqModMul, mul_comm] using congrArg Prod.snd (hm a b)
    · rintro ⟨h1, ha, hm⟩
      refine ⟨h1, fun a b => Prod.ext rfl (ha a b), ?_⟩
      intro a b
      refine Prod.ext rfl ?_
      simpa [sqModMul, mul_comm] using hm a b
  · intro A _ k d hd
    exact ⟨liftHom hd, fun a => ⟨d a, by ring⟩⟩
  · intro A _ d e c hd he
    obtain ⟨h1, ha, hm⟩ := hd
    obtain ⟨h1', ha', hm'⟩ := he
    refine ⟨⟨by simp [h1, h1'], ?_, ?_⟩, ⟨by simp [h1], ?_, ?_⟩⟩
    · intro a b
      dsimp
      rw [ha, ha']
      ring
    · intro a b
      dsimp
      rw [hm, hm']
      simp <;> ring
    · intro a b
      dsimp
      rw [ha, mul_add]
    · intro a b
      dsimp
      rw [hm]
      simp <;> ring
