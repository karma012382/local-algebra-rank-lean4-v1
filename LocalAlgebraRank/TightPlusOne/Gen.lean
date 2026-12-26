import LocalAlgebraRank.NilPeel.Seesaw

/-!
# `LocalAlgebraRank.TightPlusOne.Gen`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.TightPlusOne
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.NilPeel

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem cnt_le0_false : ∀ {r : Nat} {S : Fin r → Bool}, cnt S ≤ 0 → ∀ s, S s = false
  | 0, _, _, s => s.elim0
  | r+1, S, h, s => by
    rw [cnt_succ] at h
    cases e : S fz with
    | true =>
      rw [e] at h
      have h1 : 1 + cnt (fun t => S t.succ) ≤ 0 := h
      exact False.elim (by lin [cnt (fun t => S t.succ)] using h1)
    | false =>
      rw [e] at h
      have h1 : 0 + cnt (fun t => S t.succ) ≤ 0 := h
      have h2 : cnt (fun t => S t.succ) ≤ 0 := by lin [cnt (fun t => S t.succ)] using h1
      cases fin_cases0 s with
      | inl es => rw [es]; exact e
      | inr es => obtain ⟨s', rfl⟩ := es; exact cnt_le0_false h2 s'

theorem cover2 {k₁ k2 r : Nat} (g1 : Fin k₁ → Fin r) (g2 : Fin k2 → Fin r)
    (h1 : ∀ i j, g1 i = g1 j → i = j) (h2 : ∀ i j, g2 i = g2 j → i = j)
    (h12 : ∀ i j, g1 i ≠ g2 j) (hr : r ≤ k₁ + k2) :
    ∀ s, img g1 s = false → img g2 s = true := by
  have hinj := fapp_inj g1 g2 h1 h2 h12
  have hc := cnt_avoid (fun s => !img g1 s && !img g2 s) (fapp g1 g2) hinj (fun i => by
    cases fin_add_cases i with
    | inl hi =>
      obtain ⟨i', rfl⟩ := hi
      show (!img g1 (fapp g1 g2 (Fin.castAdd k2 i')) && !img g2 (fapp g1 g2 (Fin.castAdd k2 i'))) = false
      rw [fapp_left, img_of g1 i']; rfl
    | inr hi =>
      obtain ⟨i', rfl⟩ := hi
      show (!img g1 (fapp g1 g2 (Fin.natAdd k₁ i')) && !img g2 (fapp g1 g2 (Fin.natAdd k₁ i'))) = false
      rw [fapp_right, img_of g2 i']
      cases img g1 (g2 i') <;> rfl)
  have h0 : cnt (fun s => !img g1 s && !img g2 s) ≤ 0 := by
    lin [cnt (fun s => !img g1 s && !img g2 s), k₁, k2, r] using hc, hr
  intro s hs
  have h3 := cnt_le0_false h0 s
  cases e : img g2 s with
  | true => rfl
  | false =>
    exfalso
    have h4 : (!img g1 s && !img g2 s) = true := by rw [hs, e]; rfl
    rw [h3] at h4
    exact Bool.noConfusion h4

theorem dot_sum {n q : Nat} (u : Fin n → F) (a : Fin q → Fin n → F) :
    dot u (fun l => ∑ i, a i l) = ∑ i, dot u (a i) := by
  unfold dot
  rw [sum_congr (fun l => (sum_mul_left (u l) (fun i => a i l)).symm)]
  exact sum_comm (fun l i => u l * a i l)

theorem sum_delta1 {t : Nat} (m : Fin t) : ∑ i, (if m = i then (1 : F) else 0) = 1 := by
  have h := sum_delta_r (fun _ : Fin t => (1 : F)) m
  exact (sum_congr (fun i => (CRing.one_mul (if m = i then (1 : F) else 0)).symm)).trans h

theorem delta2 {t : Nat} (m i j : Fin t) :
    (if m = i then (1 : F) else 0) * (if m = j then (1 : F) else 0)
      = if m = i then (if i = j then 1 else 0) else 0 := by
  by_cases e : m = i
  · rw [ite_eq_left e, ite_eq_left e, CRing.one_mul]
    subst e
    rfl
  · rw [ite_eq_right e, ite_eq_right e, rzero_mul]

section dec
variable {N r : Nat} {f : (Fin N → F) → (Fin N → F) → Fin N → F} {u v w : Fin r → Fin N → F}

theorem dec_sum_left (hd : Decomp f u v w) {q : Nat} (a : Fin q → Fin N → F) (y : Fin N → F)
    (l : Fin N) : f (fun l' => ∑ i, a i l') y l = ∑ i, f (a i) y l := by
  rw [hd]
  rw [sum_congr (fun s => by rw [dot_sum (u s) a])]
  have e1 : ∀ s, (∑ i, dot (u s) (a i)) * dot (v s) y * w s l
      = ∑ i, dot (u s) (a i) * dot (v s) y * w s l := fun s => by
    rw [CRing.mul_assoc, ← sum_mul_right]
    exact sum_congr (fun i => (CRing.mul_assoc _ _ _).symm)
  rw [sum_congr e1, sum_comm]
  exact sum_congr (fun i => (hd (a i) y l).symm)

theorem dec_sum_right (hd : Decomp f u v w) {q : Nat} (x : Fin N → F) (b : Fin q → Fin N → F)
    (l : Fin N) : f x (fun l' => ∑ i, b i l') l = ∑ i, f x (b i) l := by
  rw [hd]
  rw [sum_congr (fun s => by rw [dot_sum (v s) b])]
  have e1 : ∀ s, dot (u s) x * (∑ i, dot (v s) (b i)) * w s l
      = ∑ i, dot (u s) x * dot (v s) (b i) * w s l := fun s => by
    rw [← sum_mul_left, ← sum_mul_right]
  rw [sum_congr e1, sum_comm]
  exact sum_congr (fun i => (hd x (b i) l).symm)

theorem dec_smul_right (hd : Decomp f u v w) (x : Fin N → F) (c : Fin N → F) (b : Fin N → Fin N → F)
    (l : Fin N) : f x (fun l' => ∑ i, c i * b i l') l = ∑ i, c i * f x (b i) l := by
  rw [hd]
  rw [sum_congr (fun s => by rw [dot_lin (v s) c b])]
  have e1 : ∀ s, dot (u s) x * (∑ i, c i * dot (v s) (b i)) * w s l
      = ∑ i, c i * (dot (u s) x * dot (v s) (b i) * w s l) := fun s => by
    rw [← sum_mul_left, ← sum_mul_right]
    exact sum_congr (fun i => by ring)
  rw [sum_congr e1, sum_comm]
  exact sum_congr (fun i => by rw [sum_mul_left, ← hd x (b i) l])

theorem dec_smul_left (hd : Decomp f u v w) (c : Fin N → F) (a : Fin N → Fin N → F) (y : Fin N → F)
    (l : Fin N) : f (fun l' => ∑ i, c i * a i l') y l = ∑ i, c i * f (a i) y l := by
  rw [hd]
  rw [sum_congr (fun s => by rw [dot_lin (u s) c a])]
  have e1 : ∀ s, (∑ i, c i * dot (u s) (a i)) * dot (v s) y * w s l
      = ∑ i, c i * (dot (u s) (a i) * dot (v s) y * w s l) := fun s => by
    rw [CRing.mul_assoc, ← sum_mul_right]
    exact sum_congr (fun i => by ring)
  rw [sum_congr e1, sum_comm]
  exact sum_congr (fun i => by rw [sum_mul_left, ← hd (a i) y l])

theorem dec_zero_right (hd : Decomp f u v w) (x : Fin N → F) {y : Fin N → F} (hy : ∀ q, y q = 0)
    (l : Fin N) : f x y l = 0 := by
  rw [hd]
  exact sum_eq_zero (fun s => by rw [dot_zero_of hy, rmul_zero, rzero_mul])

theorem dec_zero_left (hd : Decomp f u v w) {x : Fin N → F} (hx : ∀ q, x q = 0) (y : Fin N → F)
    (l : Fin N) : f x y l = 0 := by
  rw [hd]
  exact sum_eq_zero (fun s => by rw [dot_zero_of hx, rzero_mul, rzero_mul])

theorem dot_dec (hd : Decomp f u v w) (ζ x y : Fin N → F) :
    dot ζ (f x y) = ∑ s, dot (u s) x * dot (v s) y * dot ζ (w s) := by
  rw [dot_comm, dot_congr (fun q => hd x y q) (fun _ => rfl)]
  have h := col_fun (fun s => dot (u s) x * dot (v s) y) w ζ
  exact h.trans (sum_congr (fun s => by rw [dot_comm (w s) ζ]))

theorem dec_flip (hd : Decomp f u v w) : Decomp (fun x y => f y x) v u w := fun x y l =>
  (hd y x l).trans (sum_congr (fun s => by rw [CRing.mul_comm (dot (u s) y) (dot (v s) x)]))

theorem sand_mv (hd : Decomp f u v w) (X Y x : Fin N → F) (l : Fin N) :
    mv (fun l' j => f (f X (ev j)) Y l') x l = f (f X x) Y l := by
  have e1 : ∀ q, f X x q = f X (fun q' => ∑ j, x j * ev j q') q :=
    fun q => decomp_ext hd (fun _ => rfl) (fun q' => ev_expand x q') q
  have e2 : f (f X x) Y l = f (fun q => ∑ j, x j * f X (ev j) q) Y l :=
    decomp_ext hd (fun q => (e1 q).trans (dec_smul_right hd X x ev q)) (fun _ => rfl) l
  rw [e2, dec_smul_left hd x (fun j => f X (ev j)) Y l]
  exact sum_congr (fun j => CRing.mul_comm _ _)

end dec

theorem supp_lemma {N t r k₁ : Nat} {f : (Fin N → F) → (Fin N → F) → Fin N → F}
    {u v w : Fin r → Fin N → F} (hd : Decomp f u v w)
    (e : Fin t → Fin N → F) (hone : ∀ y l, f (fun l' => ∑ i, e i l') y l = y l)
    (σ1 : Fin k₁ → Fin r) (hKone : ∀ k i, dot (u (σ1 k)) (e i) = 0)
    (σY : Fin N → Fin r) (hcov : ∀ s, img σ1 s = false → img σY s = true)
    (yv : Fin N → Fin N → F) (hdual : ∀ k l, dot (v (σY k)) (yv l) = if k = l then 1 else 0)
    (j0 : Fin t) (b : Fin N → F) (hb : ∀ i, i ≠ j0 → ∀ l, f (e i) b l = 0)
    (ζ : Fin N → F) (hζ : ∀ y, dot ζ (f (e j0) y) = 0) :
    ∀ m, dot (v (σY m)) b * dot ζ (w (σY m)) = 0 := by

  have key1 : ∀ x : Fin N → F, (∀ k, dot (u (σ1 k)) x = 0) → ∀ l q,
      f x (yv l) q = dot (u (σY l)) x * w (σY l) q := by
    intro x hx l q
    rw [hd]
    refine (sum_single (σY l) _ (fun s hs => ?_)).trans ?_
    · cases e1 : img σ1 s with
      | true =>
        obtain ⟨k, hk⟩ := img_true e1
        rw [← hk, hx k, rzero_mul, rzero_mul]
      | false =>
        obtain ⟨l', hl'⟩ := img_true (hcov s e1)
        have hne : l' ≠ l := fun h => hs (by rw [← hl', h])
        rw [← hl', hdual l' l, ite_eq_right hne, rmul_zero, rzero_mul]
    · show dot (u (σY l)) x * dot (v (σY l)) (yv l) * w (σY l) q = _
      rw [hdual l l, ite_eq_left rfl, rmul_one]
  have hone0 : ∀ k, dot (u (σ1 k)) (fun l' => ∑ i, e i l') = 0 := fun k => by
    rw [dot_sum]; exact sum_eq_zero (fun i => hKone k i)

  have hys : ∀ l q, yv l q = dot (u (σY l)) (fun l' => ∑ i, e i l') * w (σY l) q := fun l q =>
    (hone (yv l) q).symm.trans (key1 _ hone0 l q)
  have hsne : ∀ l, dot (u (σY l)) (fun l' => ∑ i, e i l') ≠ 0 := by
    intro l h0
    have h1 := hdual l l
    rw [ite_eq_left rfl, dot_congr (fun _ => rfl) (hys l), dot_smul_right, h0, rzero_mul] at h1
    exact Fld.one_ne_zero h1.symm
  have hvw : ∀ m l, dot (u (σY l)) (fun l' => ∑ i, e i l') * dot (v (σY m)) (w (σY l))
      = if m = l then 1 else 0 := by
    intro m l
    rw [← hdual m l, dot_congr (fun _ => rfl) (hys l), dot_smul_right]
  have hvw0 : ∀ m l, m ≠ l → dot (v (σY m)) (w (σY l)) = 0 := by
    intro m l hml
    have h1 := hvw m l
    rw [ite_eq_right hml] at h1
    cases fmul_eq_zero h1 with
    | inl h2 => exact absurd h2 (hsne l)
    | inr h2 => exact h2
  have hvw1 : ∀ m, dot (v (σY m)) (w (σY m)) ≠ 0 := by
    intro m h0
    have h1 := hvw m m
    rw [ite_eq_left rfl, h0, rmul_zero] at h1
    exact Fld.one_ne_zero h1.symm

  have h3 : ∀ i, i ≠ j0 → ∀ m, dot (u (σY m)) (e i) * dot (v (σY m)) b = 0 := by
    intro i hi m
    have h0 : dot (v (σY m)) (f (e i) b) = 0 := dot_zero_of (hb i hi)
    rw [dot_dec hd] at h0
    rw [sum_single (σY m) _ (fun s hs => ?_)] at h0
    · cases fmul_eq_zero h0 with
      | inl h4 => exact h4
      | inr h4 => exact absurd h4 (hvw1 m)
    · cases e1 : img σ1 s with
      | true =>
        obtain ⟨k, hk⟩ := img_true e1
        rw [← hk, hKone k i, rzero_mul, rzero_mul]
      | false =>
        obtain ⟨l', hl'⟩ := img_true (hcov s e1)
        have hne : m ≠ l' := fun h => hs (by rw [← hl', h])
        rw [← hl', hvw0 m l' hne, rmul_zero]

  intro m
  cases fzero_em (dot (v (σY m)) b) with
  | inl h0 => rw [h0, rzero_mul]
  | inr h0 =>
    have hu0 : ∀ i, i ≠ j0 → dot (u (σY m)) (e i) = 0 := fun i hi =>
      match fmul_eq_zero (h3 i hi m) with
      | Or.inl h => h
      | Or.inr h => absurd h h0
    have hs : dot (u (σY m)) (fun l' => ∑ i, e i l') = dot (u (σY m)) (e j0) := by
      rw [dot_sum]; exact sum_single j0 _ hu0
    have h5 : dot ζ (f (e j0) (yv m)) = dot (u (σY m)) (e j0) * dot ζ (w (σY m)) := by
      rw [dot_congr (fun _ => rfl) (key1 (e j0) (fun k => hKone k j0) m), dot_smul_right]
    rw [hζ, ← hs] at h5
    cases fmul_eq_zero h5.symm with
    | inl h6 => exact absurd h6 (hsne m)
    | inr h6 => rw [h6, rmul_zero]

end

end LocalAlgebraRank.TightPlusOne
