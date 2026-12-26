import LocalAlgebraRank.MatrixKit.Tools
import LocalAlgebraRank.ReindexKit.Kit

/-!
# `LocalAlgebraRank.NilPeel.Kit`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.NilPeel
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [CRing F]

theorem rank_flip {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r) : BilinRankLE (fun y x => f x y) r := by
  obtain ⟨u, v, w, hd⟩ := hf
  exact ⟨v, u, w, fun y x k => (hd x y k).trans
    (sum_congr (fun t => by rw [CRing.mul_comm (dot (u t) x) (dot (v t) y)]))⟩

theorem decomp_xform {n m p n' m' p' r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    {u : Fin r → Fin n → F} {v : Fin r → Fin m → F} {w : Fin r → Fin p → F}
    (hd : Decomp f u v w) (A : Fin n → Fin n' → F) (B : Fin m → Fin m' → F) (Λ : Fin p' → Fin p → F) :
    Decomp (fun z z' => mv Λ (f (mv A z) (mv B z'))) (fun t => mvT A (u t)) (fun t => mvT B (v t))
      (fun t => mv Λ (w t)) := by
  intro z z' k
  show dot (Λ k) (f (mv A z) (mv B z')) = _
  rw [dot_congr (fun _ => rfl) (fun q => hd (mv A z) (mv B z') q), dot_lin]
  refine sum_congr (fun t => ?_)
  rw [dot_mv, dot_mv]
  rfl

theorem compress : ∀ {r n m p : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (u : Fin r → Fin n → F) (v : Fin r → Fin m → F) (w : Fin r → Fin p → F) (S : Fin r → Bool),
    Decomp f u v w → (∀ t, S t = false → ∀ x y k, dot (u t) x * dot (v t) y * w t k = 0) →
    BilinRankLE f (cnt S)
  | 0, _, _, _, _, u, v, w, _, hd, _ => ⟨u, v, w, hd⟩
  | r+1, n, m, p, f, u, v, w, S, hd, h0 => by
    have hg : BilinRankLE (fun x y k => ∑ t, dot (u (Fin.succ t)) x * dot (v (Fin.succ t)) y
        * w (Fin.succ t) k) (cnt (fun t => S (Fin.succ t))) :=
      compress (fun t => u t.succ) (fun t => v t.succ) (fun t => w t.succ) (fun t => S t.succ)
        (fun _ _ _ => rfl) (fun t ht => h0 t.succ ht)
    have hf : ∀ x y k, f x y k = dot (u fz) x * dot (v fz) y * w fz k
        + ∑ t, dot (u (Fin.succ t)) x * dot (v (Fin.succ t)) y * w (Fin.succ t) k :=
      fun x y k => hd x y k
    rw [cnt_succ]
    cases e : S fz with
    | false =>
      show BilinRankLE f (0 + cnt (fun t => S (Fin.succ t)))
      rw [Nat.zero_add]
      exact rank_congr (fun x y k => by rw [hf, h0 fz e, CRing.zero_add]) hg
    | true =>
      show BilinRankLE f (1 + cnt (fun t => S (Fin.succ t)))
      rw [Nat.add_comm]
      obtain ⟨u', v', w', hd'⟩ := hg
      exact ⟨fcons (u fz) u', fcons (v fz) v', fcons (w fz) w', fun x y k =>
        (hf x y k).trans (congrArg (fun z => dot (u fz) x * dot (v fz) y * w fz k + z) (hd' x y k))⟩

end

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem ker_gen : ∀ {k N : Nat} (π : Fin k → Fin N → F),
    ∃ (d : Nat) (E : Fin N → Fin d → F),
      (∀ z i, dot (π i) (mv E z) = 0) ∧
      (∀ z, (∀ l, mv E z l = 0) → ∀ j, z j = 0) ∧
      (∀ x, (∀ i, dot (π i) x = 0) → ∃ z, ∀ l, x l = mv E z l)
  | 0, N, _ => ⟨N, idM N, fun _ i => i.elim0, fun z hz j => by rw [← mv_id z j]; exact hz j,
      fun x _ => ⟨x, fun l => (mv_id x l).symm⟩⟩
  | k+1, N, π => by
    cases fin_em (fun j => π fz j = 0) with
    | inl h0 =>
      obtain ⟨d, E, h1, h2, h3⟩ := ker_gen (fun i : Fin k => π (Fin.succ i))
      refine ⟨d, E, fun z i => ?_, h2, fun x hx => h3 x (fun i => hx i.succ)⟩
      cases fin_cases0 i with
      | inl e => rw [e]; exact dot_zero_of_left h0
      | inr e => obtain ⟨i', rfl⟩ := e; exact h1 z i'
    | inr h0 =>
      obtain ⟨c', hc'⟩ := h0
      cases N with
      | zero => exact c'.elim0
      | succ N =>
        obtain ⟨d, E', h1, h2, h3⟩ :=
          ker_gen (fun i : Fin k => mvT (kerP (π fz) c') (π (Fin.succ i)))
        refine ⟨d, mm (kerP (π fz) c') E', ?_, ?_, ?_⟩
        · intro z i
          have e : dot (π i) (mv (mm (kerP (π fz) c') E') z) = dot (π i) (mv (kerP (π fz) c') (mv E' z)) :=
            dot_congr (fun _ => rfl) (fun l => mv_mm (kerP (π fz) c') E' z l)
          rw [e]
          cases fin_cases0 i with
          | inl ei => rw [ei]; exact kerP_dot hc' _
          | inr ei => obtain ⟨i', rfl⟩ := ei; rw [dot_mv]; exact h1 z i'
        · intro z hz
          apply h2
          apply kerP_inj (π fz) c'
          intro l
          rw [← mv_mm]
          exact hz l
        · intro x hx
          have hx0 : dot (π fz) x = 0 := hx fz
          have hx' : ∀ i : Fin k, dot (mvT (kerP (π fz) c') (π (Fin.succ i))) (fun j => x (skip c' j)) = 0 := by
            intro i
            rw [← dot_mv]
            exact (dot_congr (fun _ => rfl) (fun l => kerP_surj hc' hx0 l)).trans (hx i.succ)
          obtain ⟨z, hz⟩ := h3 _ hx'
          refine ⟨z, fun l => ?_⟩
          rw [mv_mm, ← mv_congr (kerP (π fz) c') hz l]
          exact (kerP_surj hc' hx0 l).symm

theorem sel_basis {N d r : Nat} (E : Fin N → Fin d → F)
    (hEi : ∀ z, (∀ l, mv E z l = 0) → ∀ j, z j = 0)
    (u : Fin r → Fin N → F) (M : Fin r → Bool)
    (h0 : ∀ z, (∀ t, M t = true → dot (u t) (mv E z) = 0) → ∀ l, mv E z l = 0) :
    ∃ (σ : Fin d → Fin r) (a : Fin d → Fin d → F),
      (∀ k l, σ k = σ l → k = l) ∧ (∀ k, M (σ k) = true) ∧
      (∀ k l, dot (u (σ k)) (mv E (a l)) = if k = l then 1 else 0) ∧
      (∀ z, (∀ k, dot (u (σ k)) (mv E z) = 0) → ∀ j, z j = 0) := by
  have hu' : ∀ z : Fin d → F,
      (∀ t, dot ((fun t j => msk (M t) (mvT E (u t) j)) t) z = 0) → ∀ j, z j = 0 := by
    intro z hz
    apply hEi
    apply h0 z
    intro t ht
    have h : dot (fun j => msk (M t) (mvT E (u t) j)) z = 0 := hz t
    rw [ht] at h
    rw [dot_mv]; exact h
  obtain ⟨σ, a, hσ, ha⟩ := info_set (fun t j => msk (M t) (mvT E (u t) j)) hu'
  have hM : ∀ k, M (σ k) = true := by
    intro k
    cases e : M (σ k) with
    | true => rfl
    | false =>
      exfalso
      have h : dot (fun j => msk (M (σ k)) (mvT E (u (σ k)) j)) (a k) = if k = k then 1 else 0 :=
        ha k k
      rw [ite_eq_left rfl, e] at h
      exact Fld.one_ne_zero (h.symm.trans (dot_zero_left _))
  have hdot : ∀ k (z : Fin d → F),
      dot (u (σ k)) (mv E z) = dot (fun j => msk (M (σ k)) (mvT E (u (σ k)) j)) z := by
    intro k z
    rw [dot_mv, hM k]; rfl
  refine ⟨σ, a, hσ, hM, fun k l => (hdot k (a l)).trans (ha k l), fun z hz => ?_⟩
  exact dual_inj (fun t j => msk (M t) (mvT E (u t) j)) σ a ha z
    (fun k => (hdot k z).symm.trans (hz k))

theorem sect_of_surj {N c : Nat} (π : Fin c → Fin N → F)
    (hs : ∀ w : Fin c → F, ∃ x, ∀ i, dot (π i) x = w i) :
    ∃ S : Fin N → Fin c → F, ∀ z i, dot (π i) (mv S z) = z i := by
  have h1 : ∀ i : Fin c, ∃ x : Fin N → F, ∀ l, dot (π l) x = ev i l := fun i => hs (ev i)
  obtain ⟨X, hX⟩ := fin_choice h1
  refine ⟨fun l i => X i l, fun z i => ?_⟩
  have e1 : ∀ l, mv (fun l i => X i l) z l = ∑ j, z j * X j l := fun l =>
    sum_congr (fun j => CRing.mul_comm _ _)
  rw [dot_congr (fun _ => rfl) e1, dot_lin]
  refine (sum_congr (fun j => ?_)).trans (sum_delta_r z i)
  rw [hX j i]
  rfl

theorem fapp_inj {k₁ k2 r : Nat} (g1 : Fin k₁ → Fin r) (g2 : Fin k2 → Fin r)
    (h1 : ∀ i j, g1 i = g1 j → i = j) (h2 : ∀ i j, g2 i = g2 j → i = j)
    (h12 : ∀ i j, g1 i ≠ g2 j) : ∀ i j, fapp g1 g2 i = fapp g1 g2 j → i = j := by
  intro i j e
  cases fin_add_cases i with
  | inl hi =>
    obtain ⟨i', rfl⟩ := hi
    cases fin_add_cases j with
    | inl hj =>
      obtain ⟨j', rfl⟩ := hj
      rw [fapp_left, fapp_left] at e
      rw [h1 i' j' e]
    | inr hj =>
      obtain ⟨j', rfl⟩ := hj
      rw [fapp_left, fapp_right] at e
      exact absurd e (h12 i' j')
  | inr hi =>
    obtain ⟨i', rfl⟩ := hi
    cases fin_add_cases j with
    | inl hj =>
      obtain ⟨j', rfl⟩ := hj
      rw [fapp_right, fapp_left] at e
      exact absurd e.symm (h12 j' i')
    | inr hj =>
      obtain ⟨j', rfl⟩ := hj
      rw [fapp_right, fapp_right] at e
      rw [h2 i' j' e]

theorem cnt_avoid3 {k₁ k2 k3 r : Nat} (S : Fin r → Bool) (g1 : Fin k₁ → Fin r) (g2 : Fin k2 → Fin r)
    (g3 : Fin k3 → Fin r) (h1 : ∀ i j, g1 i = g1 j → i = j) (h2 : ∀ i j, g2 i = g2 j → i = j)
    (h3 : ∀ i j, g3 i = g3 j → i = j) (h12 : ∀ i j, g1 i ≠ g2 j) (h13 : ∀ i j, g1 i ≠ g3 j)
    (h23 : ∀ i j, g2 i ≠ g3 j) (hS1 : ∀ i, S (g1 i) = false) (hS2 : ∀ i, S (g2 i) = false)
    (hS3 : ∀ i, S (g3 i) = false) : cnt S + (k₁ + k2 + k3) ≤ r := by
  have hi12 := fapp_inj g1 g2 h1 h2 h12
  have hdis : ∀ i j, fapp g1 g2 i ≠ g3 j := by
    intro i j
    cases fin_add_cases i with
    | inl hi => obtain ⟨i', rfl⟩ := hi; rw [fapp_left]; exact h13 i' j
    | inr hi => obtain ⟨i', rfl⟩ := hi; rw [fapp_right]; exact h23 i' j
  have hall := fapp_inj (fapp g1 g2) g3 hi12 h3 hdis
  refine cnt_avoid S (fapp (fapp g1 g2) g3) hall (fun i => ?_)
  cases fin_add_cases i with
  | inl hi =>
    obtain ⟨i', rfl⟩ := hi
    rw [fapp_left]
    cases fin_add_cases i' with
    | inl hi2 => obtain ⟨i'', rfl⟩ := hi2; rw [fapp_left]; exact hS1 i''
    | inr hi2 => obtain ⟨i'', rfl⟩ := hi2; rw [fapp_right]; exact hS2 i''
  | inr hi => obtain ⟨i', rfl⟩ := hi; rw [fapp_right]; exact hS3 i'

theorem dim_count {N d k : Nat} (π : Fin k → Fin N → F)
    (hs : ∀ w : Fin k → F, ∃ x, ∀ i, dot (π i) x = w i)
    (E : Fin N → Fin d → F) (hE : ∀ x, (∀ i, dot (π i) x = 0) → ∃ z, ∀ l, x l = mv E z l) :
    N ≤ d + k := by
  obtain ⟨S, hS⟩ := sect_of_surj π hs
  cases Nat.lt_or_ge (d + k) N with
  | inr h => exact h
  | inl h =>
    exfalso
    obtain ⟨φ, ⟨j0, hj0⟩, hφ⟩ :=
      exists_kernel (fapp (fun j l => E l j) (fun i l => S l i) : Fin (d + k) → Fin N → F) h
    have hE0 : ∀ j, mvT E φ j = 0 := by
      intro j
      have h1 := hφ (Fin.castAdd k j)
      rw [fapp_left] at h1
      exact (dot_comm _ _).trans h1
    have hS0 : ∀ i, mvT S φ i = 0 := by
      intro i
      have h1 := hφ (Fin.natAdd d i)
      rw [fapp_right] at h1
      exact (dot_comm _ _).trans h1
    have key : ∀ x : Fin N → F, dot φ x = 0 := by
      intro x
      have hker : ∀ i, dot (π i) (fun l => x l - mv S (fun i' => dot (π i') x) l) = 0 := fun i => by
        rw [dot_sub_right, hS _ i, rsub_self]
      obtain ⟨z, hz⟩ := hE _ hker
      have hx : ∀ l, x l = mv S (fun i' => dot (π i') x) l + mv E z l := fun l => by
        rw [← hz l, CRing.sub_eq, radd_left_comm, radd_neg, radd_zero]
      rw [dot_congr (fun _ => rfl) hx, dot_add_right, dot_mv, dot_mv,
        dot_zero_of_left hS0, dot_zero_of_left hE0, radd_zero]
    have h2 := key (ev j0)
    rw [dot_ev] at h2
    exact hj0 h2

end

end LocalAlgebraRank.NilPeel
