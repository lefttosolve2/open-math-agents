import OMAStatements.S_mo_445640
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_445640

namespace OMA.X445640

variable {R : Type} [CommRing R]

theorem dl_of (g f c : R) (e : g = c * f) : DistLe g f := ⟨1, c, by simpa using e⟩

theorem dl_trans {a b c : R} (h1 : DistLe a b) (h2 : DistLe b c) : DistLe a c := by
  obtain ⟨k, x, hk⟩ := h1
  obtain ⟨l, y, hl⟩ := h2
  exact ⟨k * l, x ^ l * y, by rw [pow_mul, hk, mul_pow, hl]; ring⟩

theorem cover2_iff (h f g : R) :
    IsZariskiCover h [f, g] ↔ ∃ (k : ℕ) (a b : R), h ^ k = a * f + b * g := by
  constructor
  · rintro ⟨k, cs, hl, hs⟩
    match cs, hl with
    | [a, b], _ => exact ⟨k, a, b, by rw [← hs]; simp [listSum]⟩
  · rintro ⟨k, a, b, e⟩
    exact ⟨k, [a, b], rfl, by rw [e]; simp [listSum]⟩

theorem listSum_zip_mul (a : R) : ∀ (cs fs : List R),
    listSum (List.zipWith (· * ·) (cs.map (a * ·)) fs) = a * listSum (List.zipWith (· * ·) cs fs)
  | [], _ => by simp [listSum]
  | _ :: _, [] => by simp [listSum]
  | c :: cs, f :: fs => by
    simp only [List.map_cons, List.zipWith_cons_cons, listSum]
    rw [listSum_zip_mul a cs fs]; ring

theorem split_cover {h f : R} {fs : List R} (hc : IsZariskiCover h (f :: fs)) :
    ∃ v : R, IsZariskiCover h [f, v] ∧ ∀ a b : R, b = a * v → IsZariskiCover b fs := by
  obtain ⟨k, cs, hl, hs⟩ := hc
  match cs, hl with
  | c0 :: cs', hl' =>
    refine ⟨listSum (List.zipWith (· * ·) cs' fs), (cover2_iff _ _ _).2 ⟨k, c0, 1, ?_⟩, ?_⟩
    · rw [← hs]; simp [listSum]
    · intro a b e
      refine ⟨1, cs'.map (a * ·), by simpa using hl', ?_⟩
      rw [listSum_zip_mul, e, pow_one]

theorem part1 (h f : R) (fs : List R) (hc : IsZariskiCover h (f :: fs)) :
    ∃ u v : R, IsZariskiCover h [u, v] ∧ DistLe (h * u) (h * f) ∧ IsZariskiCover (h * v) fs := by
  obtain ⟨v, h1, h2⟩ := split_cover hc
  exact ⟨f, v, h1, dl_of _ _ 1 (by ring), h2 h _ rfl⟩

theorem part2 (F : ZariskiPresheaf R) (h f g : R) :
    SatisfiesCechOn F h [f, g] ↔ IsBinaryPullbackSquare F h f g := by
  constructor
  · rintro ⟨hsep, hglue⟩
    refine ⟨fun x y hf hg e1 e2 => hsep x y ?_, fun xf xg hfgf hfgg e => ?_⟩
    · intro i hi
      match i with
      | ⟨0, _⟩ => exact e1
      | ⟨1, _⟩ => exact e2
    · let xs : ∀ i : Fin [f, g].length, F.sec (h * [f, g][i]) := fun i =>
        match i with
        | ⟨0, _⟩ => xf
        | ⟨1, _⟩ => xg
      have hd : IsCechDatum F h [f, g] xs := by
        intro i j hi hj
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact e
        | ⟨1, _⟩, ⟨0, _⟩ =>
          have s : DistLe (h * (g * f)) (h * (f * g)) := dl_of _ _ 1 (by ring)
          show F.res hi xg = F.res hj xf
          rw [← F.res_comp s hfgg hi, ← F.res_comp s hfgf hj, e]
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
      obtain ⟨x, hx⟩ := hglue xs hd
      exact ⟨x, fun hf => hx ⟨0, by simp⟩ hf, fun hg => hx ⟨1, by simp⟩ hg⟩
  · rintro ⟨hsep, hglue⟩
    refine ⟨fun x y hxy => hsep x y (dl_of _ _ f (by ring)) (dl_of _ _ g (by ring))
      (hxy ⟨0, by simp⟩ _) (hxy ⟨1, by simp⟩ _), fun xs hd => ?_⟩
    obtain ⟨x, hx1, hx2⟩ := hglue (xs ⟨0, by simp⟩) (xs ⟨1, by simp⟩)
      (dl_of _ _ g (by ring)) (dl_of _ _ f (by ring)) (hd ⟨0, by simp⟩ ⟨1, by simp⟩ _ _)
    refine ⟨x, fun i hi => ?_⟩
    match i with
    | ⟨0, _⟩ => exact hx1 hi
    | ⟨1, _⟩ => exact hx2 hi


theorem datum_res (F : ZariskiPresheaf R) {h : R} {fs : List R}
    {xs : ∀ i : Fin fs.length, F.sec (h * fs[i])} (hd : IsCechDatum F h fs xs)
    (i j : Fin fs.length) (a : R) (ha : DistLe a (h * (fs[i] * fs[j])))
    (hai : DistLe a (h * fs[i])) (haj : DistLe a (h * fs[j])) :
    F.res hai (xs i) = F.res haj (xs j) := by
  have hi : DistLe (h * (fs[i] * fs[j])) (h * fs[i]) := dl_of _ _ fs[j] (by ring)
  have hj : DistLe (h * (fs[i] * fs[j])) (h * fs[j]) := dl_of _ _ fs[i] (by ring)
  rw [← F.res_comp ha hi hai, ← F.res_comp ha hj haj, hd i j hi hj]

theorem empty_on (F : ZariskiPresheaf R) (hE : SatisfiesEmptyCover F) (h : R)
    (hc : IsZariskiCover h []) : SatisfiesCechOn F h [] := by
  obtain ⟨k, cs, _, hs⟩ := hc
  have hk : h ^ k = 0 := by rw [← hs]; cases cs <;> simp [listSum]
  obtain ⟨⟨x, -⟩, hu⟩ := hE h ⟨k, hk⟩
  exact ⟨fun a b _ => hu a b, fun _ _ => ⟨x, fun i => i.elim0⟩⟩

theorem desc_of_binary (F : ZariskiPresheaf R) (hE : SatisfiesEmptyCover F)
    (hB : ∀ h f g : R, IsZariskiCover h [f, g] → IsBinaryPullbackSquare F h f g) :
    ∀ (fs : List R) (h : R), IsZariskiCover h fs → SatisfiesCechOn F h fs := by
  intro fs
  induction fs with
  | nil => exact fun h hc => empty_on F hE h hc
  | cons f fs ih =>
    intro h hc
    obtain ⟨v, hcv, hcs⟩ := split_cover hc
    have B := hB h f v hcv
    obtain ⟨k0, a0, b0, e0⟩ := (cover2_iff _ _ _).1 hcv
    have hcov2 : ∀ t : R, IsZariskiCover (h * t) [f, v] := fun t =>
      (cover2_iff _ _ _).2 ⟨k0, t ^ k0 * a0, t ^ k0 * b0, by rw [mul_pow, e0]; ring⟩
    refine ⟨fun x y hxy => ?_, fun xs hd => ?_⟩
    · refine B.1 x y (dl_of _ _ f (by ring)) (dl_of _ _ v (by ring)) (hxy ⟨0, by simp⟩ _) ?_
      refine (ih (h * v) (hcs h _ rfl)).1 _ _ (fun i hi => ?_)
      have d1 : DistLe (h * v * fs[i]) (h * (f :: fs)[i.succ]) := dl_of _ _ v (by simp; ring)
      have d2 : DistLe (h * (f :: fs)[i.succ]) h := dl_of _ _ fs[i] (by simp; ring)
      rw [F.res_comp hi _ (dl_trans d1 d2), F.res_comp hi _ (dl_trans d1 d2), ← F.res_comp d1 d2, ← F.res_comp d1 d2, hxy i.succ d2]
    · let xf : F.sec (h * f) := xs ⟨0, by simp⟩
      have dys : ∀ i : Fin fs.length, DistLe (h * v * fs[i]) (h * (f :: fs)[i.succ]) :=
        fun i => dl_of _ _ v (by simp; ring)
      let ys : ∀ i : Fin fs.length, F.sec (h * v * fs[i]) := fun i => F.res (dys i) (xs i.succ)
      have hdy : IsCechDatum F (h * v) fs ys := by
        intro i j hi hj
        show F.res hi (F.res (dys i) (xs i.succ)) = F.res hj (F.res (dys j) (xs j.succ))
        rw [F.res_comp hi (dys i) (dl_trans hi (dys i)), F.res_comp hj (dys j) (dl_trans hj (dys j))]
        exact datum_res F hd i.succ j.succ _ (dl_of _ _ v (by simp; ring)) _ _
      obtain ⟨y, hy⟩ := (ih (h * v) (hcs h _ rfl)).2 ys hdy
      have dfv : DistLe (h * (f * v)) (h * f) := dl_of _ _ v (by ring)
      have dvv : DistLe (h * (f * v)) (h * v) := dl_of _ _ f (by ring)
      have hagree : F.res dfv xf = F.res dvv y := by
        refine (ih (h * (f * v)) (hcs (h * f) _ (by ring))).1 _ _ (fun i hi => ?_)
        have e1 : DistLe (h * (f * v) * fs[i]) (h * v * fs[i]) := dl_of _ _ f (by ring)
        have e2 : DistLe (h * v * fs[i]) (h * v) := dl_of _ _ fs[i] (by ring)
        rw [F.res_comp hi dfv (dl_trans hi dfv), F.res_comp hi dvv (dl_trans hi dvv),
          ← F.res_comp e1 e2 (dl_trans hi dvv), hy i e2]
        show _ = F.res e1 (F.res (dys i) (xs i.succ))
        rw [F.res_comp e1 (dys i) (dl_trans e1 (dys i))]
        exact datum_res F hd ⟨0, by simp⟩ i.succ _ (dl_of _ _ v (by simp; ring)) _ _
      obtain ⟨x, hxf, hxv⟩ := B.2 xf y dfv dvv hagree
      refine ⟨x, fun i => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hi; exact hxf hi
      · intro hi
        have B' := hB _ f v (hcov2 (f :: fs)[i'.succ])
        have q1 : DistLe (h * (f :: fs)[i'.succ] * f) (h * (f :: fs)[i'.succ]) := dl_of _ _ f (by ring)
        have q2 : DistLe (h * (f :: fs)[i'.succ] * v) (h * (f :: fs)[i'.succ]) := dl_of _ _ v (by ring)
        refine B'.1 _ _ q1 q2 ?_ ?_
        · have c1 : DistLe (h * (f :: fs)[i'.succ] * f) (h * f) :=
            dl_of _ _ (f :: fs)[i'.succ] (by ring)
          have hf' : DistLe (h * f) h := dl_of _ _ f (by ring)
          rw [F.res_comp q1 hi (dl_trans c1 hf'), ← F.res_comp c1 hf' (dl_trans c1 hf'), hxf hf']
          exact datum_res F hd ⟨0, by simp⟩ i'.succ _ (dl_of _ _ 1 (by simp; ring)) _ _
        · have c2 : DistLe (h * (f :: fs)[i'.succ] * v) (h * v * fs[i']) := dl_of _ _ 1 (by simp; ring)
          have c3 : DistLe (h * v * fs[i']) (h * v) := dl_of _ _ fs[i'] (by ring)
          have hv' : DistLe (h * v) h := dl_of _ _ v (by ring)
          have T := dl_trans c2 (dl_trans c3 hv')
          rw [F.res_comp q2 hi T, ← F.res_comp c2 (dl_trans c3 hv') T,
            ← F.res_comp c3 hv' (dl_trans c3 hv'), hxv hv', hy i' c3]
          show F.res c2 (F.res (dys i') (xs i'.succ)) = _
          rw [F.res_comp c2 (dys i') (dl_trans c2 (dys i'))]


theorem part3 (F : ZariskiPresheaf R) :
    SatisfiesCechDescent F ↔ SatisfiesBinaryZariskiDescent F := by
  constructor
  · intro hD
    refine ⟨fun h ⟨k, hk⟩ => ?_, fun h f g hc => (part2 F h f g).1 (hD h [f, g] hc)⟩
    obtain ⟨hs, hg⟩ := hD h [] ⟨k, [], rfl, by rw [hk]; simp [listSum]⟩
    obtain ⟨x, -⟩ := hg (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨⟨x, trivial⟩, fun a b => hs a b (fun i => i.elim0)⟩
  · rintro ⟨hE, hB⟩ h fs hc
    exact desc_of_binary F hE hB fs h hc

def emptyF (R : Type) [CommRing R] : ZariskiPresheaf R where
  sec := fun _ => Empty
  res := fun _ x => x.elim
  res_id := fun _ _ x => x.elim
  res_comp := fun _ _ _ x => x.elim

theorem part4 : ∃ (F : ZariskiPresheaf R),
        (∀ h f g : R, IsZariskiCover h [f, g] → IsBinaryPullbackSquare F h f g) ∧
        ¬ SatisfiesEmptyCover F ∧ ¬ SatisfiesCechDescent F := by
  refine ⟨emptyF R, fun h f g _ => ⟨fun x => x.elim, fun x => x.elim⟩, fun hE => ?_, fun hD => ?_⟩
  · obtain ⟨⟨x, -⟩, -⟩ := hE 0 ⟨1, pow_one 0⟩
    exact x.elim
  · obtain ⟨-, hg⟩ := hD 0 [] ⟨1, [], rfl, by simp [listSum]⟩
    obtain ⟨x, -⟩ := hg (fun i => i.elim0) (fun i => i.elim0)
    exact x.elim

theorem rel_equiv (f : R) : Equivalence (RingLocRel R f) where
  refl p := ⟨0, by ring⟩
  symm := by
    rintro p q ⟨n, hn⟩
    exact ⟨n, by linear_combination -hn⟩
  trans := by
    rintro p q r ⟨n1, h1⟩ ⟨n2, h2⟩
    exact ⟨n1 + n2 + q.2, by linear_combination (f ^ (n2 + r.2)) * h1 + (f ^ (n1 + p.2)) * h2⟩

theorem loc_eq_iff (f : R) (p q : R × ℕ) :
    (Quot.mk (RingLocRel R f) p = Quot.mk (RingLocRel R f) q) ↔ RingLocRel R f p q :=
  ⟨fun e => (rel_equiv f).eqvGen_iff.1 (Quot.eqvGen_exact e), Quot.sound⟩

def resFun {g f : R} (k : ℕ) (c : R) (hk : g ^ k = c * f) : RingLoc R f → RingLoc R g :=
  Quot.lift (fun p => Quot.mk (RingLocRel R g) (c ^ p.2 * p.1, k * p.2)) (by
    rintro p q ⟨n, hn⟩
    refine Quot.sound ⟨k * n, ?_⟩
    simp only [pow_mul, hk]
    linear_combination (c ^ (n + p.2 + q.2)) * hn)

theorem resFun_eq {g f : R} (k : ℕ) (c : R) (hk : g ^ k = c * f) (k' : ℕ) (c' : R)
    (hk' : g ^ k' = c' * f) : resFun k c hk = resFun k' c' hk' := by
  funext x
  induction x using Quot.ind with
  | mk p =>
    refine Quot.sound ⟨0, ?_⟩
    simp only [pow_mul, hk, hk']
    ring

noncomputable def resL {g f : R} (hgf : DistLe g f) : RingLoc R f → RingLoc R g :=
  resFun (Classical.choose hgf) (Classical.choose (Classical.choose_spec hgf))
    (Classical.choose_spec (Classical.choose_spec hgf))

theorem res_spec {g f : R} (hgf : DistLe g f) (k : ℕ) (c : R) (hk : g ^ k = c * f)
    (p : R × ℕ) : resL hgf (Quot.mk _ p) = Quot.mk _ (c ^ p.2 * p.1, k * p.2) := by
  unfold resL
  rw [resFun_eq _ _ _ k c hk]
  rfl

theorem resL_id (f : R) (h : DistLe f f) (x : RingLoc R f) : resL h x = x := by
  induction x using Quot.ind with
  | mk p =>
    rw [res_spec h 1 1 (by ring)]
    congr 1
    ext
    · simp only; ring
    · simp only; ring

theorem resL_comp {h g f : R} (hg : DistLe h g) (gf : DistLe g f) (hf : DistLe h f)
    (x : RingLoc R f) : resL hg (resL gf x) = resL hf x := by
  obtain ⟨k1, c1, e1⟩ : ∃ k c, h ^ k = c * g := id hg
  obtain ⟨k2, c2, e2⟩ : ∃ k c, g ^ k = c * f := id gf
  induction x using Quot.ind with
  | mk p =>
    rw [res_spec _ k2 c2 e2, res_spec _ k1 c1 e1,
      res_spec _ (k1 * k2) (c1 ^ k2 * c2) (by rw [pow_mul, e1, mul_pow, e2]; ring)]
    congr 1
    ext
    · simp only; ring
    · simp only; ring

noncomputable def structF (R : Type) [CommRing R] : ZariskiPresheaf R :=
  ⟨RingLoc R, resL, resL_id, resL_comp⟩

theorem rad_pow {h f g : R} {k : ℕ} {a b : R} (e : h ^ k = a * f + b * g) (N : ℕ) :
    ∃ (K : ℕ) (a' b' : R), h ^ K = a' * f ^ N + b' * g ^ N := by
  let I := Ideal.span ({f ^ N, g ^ N} : Set R)
  have hf : f ∈ I.radical := ⟨N, Ideal.subset_span (by simp)⟩
  have hg : g ∈ I.radical := ⟨N, Ideal.subset_span (by simp)⟩
  have hh : h ^ k ∈ I.radical := by
    rw [e]; exact I.radical.add_mem (I.radical.mul_mem_left a hf) (I.radical.mul_mem_left b hg)
  obtain ⟨n, hn⟩ := hh
  obtain ⟨a', b', hab⟩ := Ideal.mem_span_pair.1 hn
  exact ⟨k * n, a', b', by rw [pow_mul, ← hab]⟩

theorem struct_sep {h f g : R} {k : ℕ} {a b : R} (e : h ^ k = a * f + b * g)
    (p q : R × ℕ)
    (e1 : resL (dl_of (h * f) h f (by ring)) (Quot.mk (RingLocRel R h) p) =
      resL (dl_of (h * f) h f (by ring)) (Quot.mk (RingLocRel R h) q))
    (e2 : resL (dl_of (h * g) h g (by ring)) (Quot.mk (RingLocRel R h) p) =
      resL (dl_of (h * g) h g (by ring)) (Quot.mk (RingLocRel R h) q)) :
    Quot.mk (RingLocRel R h) p = Quot.mk (RingLocRel R h) q := by
  rw [res_spec _ 1 f (by ring), res_spec _ 1 f (by ring)] at e1
  rw [res_spec _ 1 g (by ring), res_spec _ 1 g (by ring)] at e2
  obtain ⟨n, hn⟩ := (loc_eq_iff _ _ _).1 e1
  obtain ⟨n2, hn2⟩ := (loc_eq_iff _ _ _).1 e2
  simp only [one_mul] at hn hn2
  have e1' : h ^ n * f ^ (n + p.2 + q.2) * (h ^ q.2 * p.1 - h ^ p.2 * q.1) = 0 := by
    linear_combination hn
  have e2' : h ^ n2 * g ^ (n2 + p.2 + q.2) * (h ^ q.2 * p.1 - h ^ p.2 * q.1) = 0 := by
    linear_combination hn2
  obtain ⟨K, a', b', hK⟩ := rad_pow e (n + p.2 + q.2 + (n2 + p.2 + q.2))
  refine Quot.sound ⟨K + n + n2, ?_⟩
  linear_combination (h ^ n2 * f ^ (n2 + p.2 + q.2) * a') * e1' +
    (h ^ n * g ^ (n + p.2 + q.2) * b') * e2' +
    (h ^ (n + n2) * (h ^ q.2 * p.1 - h ^ p.2 * q.1)) * hK

theorem struct_glue {h f g : R} {k : ℕ} {a b : R} (e : h ^ k = a * f + b * g)
    (p q : R × ℕ)
    (e0 : resL (dl_of (h * (f * g)) (h * f) g (by ring)) (Quot.mk (RingLocRel R (h * f)) p) =
      resL (dl_of (h * (f * g)) (h * g) f (by ring)) (Quot.mk (RingLocRel R (h * g)) q)) :
    ∃ x : RingLoc R h,
      resL (dl_of (h * f) h f (by ring)) x = Quot.mk (RingLocRel R (h * f)) p ∧
      resL (dl_of (h * g) h g (by ring)) x = Quot.mk (RingLocRel R (h * g)) q := by
  rw [res_spec _ 1 g (by ring), res_spec _ 1 f (by ring)] at e0
  obtain ⟨n, hn⟩ := (loc_eq_iff _ _ _).1 e0
  simp only [one_mul] at hn
  have hPQ : g ^ (p.2 + n + q.2) * ((h * f) ^ (n + q.2) * p.1) -
      f ^ (p.2 + n + q.2) * ((h * g) ^ (n + p.2) * q.1) = 0 := by
    linear_combination hn
  obtain ⟨K, a', b', hK⟩ := rad_pow e (p.2 + n + q.2)
  refine ⟨Quot.mk _ (a' * ((h * f) ^ (n + q.2) * p.1) + b' * ((h * g) ^ (n + p.2) * q.1),
    p.2 + n + q.2 + K), ?_, ?_⟩
  · rw [res_spec _ 1 f (by ring)]
    refine Quot.sound ⟨0, ?_⟩
    simp only [one_mul]
    linear_combination (-(h * f) ^ p.2 * f ^ K * ((h * f) ^ (n + q.2) * p.1)) * hK +
      (-(h * f) ^ p.2 * f ^ K * b') * hPQ
  · rw [res_spec _ 1 g (by ring)]
    refine Quot.sound ⟨0, ?_⟩
    simp only [one_mul]
    linear_combination (-(h * g) ^ q.2 * g ^ K * ((h * g) ^ (n + p.2) * q.1)) * hK +
      ((h * g) ^ q.2 * g ^ K * a') * hPQ

theorem struct_binary : SatisfiesBinaryZariskiDescent (structF R) := by
  refine ⟨?_, ?_⟩
  · rintro h ⟨k, hk⟩
    refine ⟨⟨Quot.mk _ (0, 0), trivial⟩, fun x y => ?_⟩
    induction x using Quot.ind with
    | mk p =>
      induction y using Quot.ind with
      | mk q => exact Quot.sound ⟨k, by rw [hk]; ring⟩
  intro h f g hc
  obtain ⟨k, a, b, e⟩ := (cover2_iff h f g).1 hc
  refine ⟨fun x y hf hg e1 e2 => ?_, fun xf xg hfgf hfgg e0 => ?_⟩
  · induction x using Quot.ind with
    | mk p =>
      induction y using Quot.ind with
      | mk q => exact struct_sep e p q e1 e2
  · induction xf using Quot.ind with
    | mk p =>
      induction xg using Quot.ind with
      | mk q =>
        obtain ⟨x, h1, h2⟩ := struct_glue e p q e0
        exact ⟨x, fun _ => h1, fun _ => h2⟩

theorem part5 : ∃ (res : ∀ {g f : R}, DistLe g f → RingLoc R f → RingLoc R g)
         (res_id : ∀ (f : R) (h : DistLe f f) (x : RingLoc R f), res h x = x)
         (res_comp : ∀ {h g f : R} (hg : DistLe h g) (gf : DistLe g f) (hf : DistLe h f)
           (x : RingLoc R f), res hg (res gf x) = res hf x),
        let F : ZariskiPresheaf R := ⟨RingLoc R, res, res_id, res_comp⟩
        (∀ (g f : R) (hgf : DistLe g f), IsRingLocMap R g f (res hgf)) ∧
        SatisfiesBinaryZariskiDescent F ∧
        SatisfiesCechDescent F := by
  refine ⟨@resL R _, resL_id, resL_comp, ?_⟩
  show (∀ (g f : R) (hgf : DistLe g f), IsRingLocMap R g f (resL hgf)) ∧
    SatisfiesBinaryZariskiDescent (structF R) ∧ SatisfiesCechDescent (structF R)
  refine ⟨fun g f hgf k c hk a m => res_spec hgf k c hk (a, m), struct_binary,
    (part3 _).2 struct_binary⟩

end OMA.X445640

theorem OMA.solution : type_of% @OMA.S_mo_445640.main := by
  intro R _
  exact ⟨OMA.X445640.part1, OMA.X445640.part2, OMA.X445640.part3, OMA.X445640.part4,
    OMA.X445640.part5⟩
