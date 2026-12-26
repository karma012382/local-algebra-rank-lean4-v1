import LocalAlgebraRank.J4k.Defs
import LocalAlgebraRank.Js2.Lower

/-!
# `LocalAlgebraRank.J4k.Lower`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.J4k
open LocalAlgebraRank.Foundations LocalAlgebraRank.NilPeel LocalAlgebraRank.Js2 LocalAlgebraRank.MatrixKit

def oeqB : Option Nat → Option Nat → Bool
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some a, some b => Nat.beq a b

theorem oeqB_sound : ∀ {a b : Option Nat}, oeqB a b = true → a = b
  | none, none, _ => rfl
  | none, some _, h => Bool.noConfusion h
  | some _, none, h => Bool.noConfusion h
  | some _, some _, h => by rw [Nat.eq_of_beq_eq_true h]

def beqB : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem beqB_sound : ∀ {a b : Bool}, beqB a b = true → a = b
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | false, false, _ => rfl

def oltB (o : Option Nat) (n : Nat) : Bool :=
  match o with
  | none => true
  | some a => Nat.blt a n

theorem oltB_sound {o : Option Nat} {n : Nat} (h : oltB o n = true) : ∀ m, o = some m → m < n := by
  intro m e
  rw [e] at h
  exact Nat.le_of_ble_eq_true h

def chkLt (s k : Nat) : Bool :=
  allFin (s+k) fun i => allFin (s+k) fun j => oltB (jprodK s k i.val j.val) (s+k)

def chkAssoc (s k : Nat) : Bool :=
  allFin (s+k) fun i => allFin (s+k) fun j => allFin (s+k) fun t =>
    oeqB (Option.bind (jprodK s k i.val j.val) (fun a => jprodK s k a t.val))
         (Option.bind (jprodK s k j.val t.val) (fun b => jprodK s k i.val b))

def chkComm (s k : Nat) : Bool :=
  allFin (s+k) fun i => allFin (s+k) fun j => oeqB (jprodK s k i.val j.val) (jprodK s k j.val i.val)

def chkUnit (s k : Nat) : Bool :=
  allFin (s+k) fun j => oeqB (jprodK s k 0 j.val) (some j.val)

def chkHom (s k : Nat) : Bool :=
  allFin (s+k) fun a => allFin (s+k) fun b => allFin (s+k) fun c =>
    beqB (jcoefK s (k+1) a.val b.val c.val) (jcoefK s k a.val b.val c.val)

def chkTop (s k : Nat) : Bool :=
  allFin (s+k+1) fun j => allFin (s+k) fun c =>
    (!jcoefK s (k+1) (s+k) j.val c.val) && (!jcoefK s (k+1) j.val (s+k) c.val)

def chkTopTop (s k : Nat) : Bool :=
  allFin (s+k+1) fun l => !jcoefK s (k+1) (s+k) (s+k) l.val

def chkSame42 : Bool :=
  allFin 6 fun a => allFin 6 fun b => allFin 6 fun c => beqB (jcoefK 4 2 a.val b.val c.val) (jcoef 4 a.val b.val c.val)

theorem chk_43 : chkLt 4 3 = true ∧ chkAssoc 4 3 = true ∧ chkComm 4 3 = true ∧ chkUnit 4 3 = true :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem chk_44 : chkLt 4 4 = true ∧ chkAssoc 4 4 = true ∧ chkComm 4 4 = true ∧ chkUnit 4 4 = true :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem chk_peel42 : chkHom 4 2 = true ∧ chkTop 4 2 = true ∧ chkTopTop 4 2 = true := ⟨rfl, rfl, rfl⟩
theorem chk_peel43 : chkHom 4 3 = true ∧ chkTop 4 3 = true ∧ chkTopTop 4 3 = true := ⟨rfl, rfl, rfl⟩
theorem chk_same42 : chkSame42 = true := rfl

section
variable {K : Type} [Field' K]

theorem jTK_ind (s k : Nat) (i j l : Fin (s+k)) :
    jTK K s k i j l = ind (jprodK s k i.val j.val) l.val := rfl

theorem jprodK_lt {s k : Nat} (h : chkLt s k = true) (i j : Fin (s+k)) :
    ∀ m, jprodK s k i.val j.val = some m → m < s+k :=
  oltB_sound (allFin_sound (allFin_sound h i) j)

theorem jTK_assoc {s k : Nat} (hl : chkLt s k = true) (ha : chkAssoc s k = true) : Assoc (jTK K s k) := by
  apply assoc_of_struct
  intro i j t l
  have e1 : ∑ a, jTK K s k i j a * jTK K s k a t l
      = ind (Option.bind (jprodK s k i.val j.val) (fun a => jprodK s k a t.val)) l.val :=
    sum_ind (jprodK s k i.val j.val) (jprodK_lt hl i j) (fun a => jprodK s k a t.val) l.val
  have e2 : ∑ a, jTK K s k j t a * jTK K s k i a l
      = ind (Option.bind (jprodK s k j.val t.val) (fun b => jprodK s k i.val b)) l.val :=
    sum_ind (jprodK s k j.val t.val) (jprodK_lt hl j t) (fun b => jprodK s k i.val b) l.val
  rw [e1, e2, oeqB_sound (allFin_sound (allFin_sound (allFin_sound ha i) j) t)]

theorem jTK_symm {s k : Nat} (hc : chkComm s k = true) (i j l : Fin (s+k)) :
    jTK K s k i j l = jTK K s k j i l := by
  rw [jTK_ind, jTK_ind, oeqB_sound (allFin_sound (allFin_sound hc i) j)]

theorem jTK_comm {s k : Nat} (hc : chkComm s k = true) (x y : Fin (s+k) → K) (l : Fin (s+k)) :
    bil (jTK K s k) x y l = bil (jTK K s k) y x l := by
  show ∑ i, ∑ j, x i * y j * jTK K s k i j l = ∑ i, ∑ j, y i * x j * jTK K s k i j l
  rw [sum_comm]
  exact sum_congr (fun i => sum_congr (fun j => by rw [jTK_symm hc j i l, CRing.mul_comm (x j) (y i)]))

theorem jTK_unit {s k : Nat} (hc : chkComm s k = true) (hu : chkUnit s k = true) (h0 : 0 < s + k) :
    UnitE (jTK K s k) (ev ⟨0, h0⟩) := by
  have hj : ∀ j : Fin (s+k), jprodK s k 0 j.val = some j.val := fun j => oeqB_sound (allFin_sound hu j)
  have hl : ∀ x l, bil (jTK K s k) (ev ⟨0, h0⟩) x l = x l := by
    intro x l
    rw [bil_ev_left]
    refine (sum_single l _ (fun j hj' => ?_)).trans ?_
    · rw [jTK_ind, show (⟨0, h0⟩ : Fin (s+k)).val = 0 from rfl, hj j,
        ind_some_ne (fun e => hj' (Fin.ext e)), rmul_zero]
    · rw [jTK_ind, show (⟨0, h0⟩ : Fin (s+k)).val = 0 from rfl, hj l, ind_some_self, rmul_one]
  exact ⟨hl, fun x l => (jTK_comm hc x (ev ⟨0, h0⟩) l).trans (hl x l)⟩

def lastF (n : Nat) : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩

theorem skip_last_val {n : Nat} (j : Fin n) : (skip (lastF n) j).val = j.val := by
  unfold skip
  rw [ite_eq_left (show j.val < (lastF n).val from j.isLt)]

def peelL (n : Nat) : Fin n → Fin (n+1) → K := fun c => ev (skip (lastF n) c)

theorem mv_peelL (n : Nat) (x : Fin (n+1) → K) (c : Fin n) : mv (peelL n) x c = x (skip (lastF n) c) :=
  dot_ev_left x _

theorem peelL_hom {n : Nat} (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → K) (T' : Fin n → Fin n → Fin n → K)
    (hsk : ∀ a b c : Fin n, T (skip (lastF n) a) (skip (lastF n) b) (skip (lastF n) c) = T' a b c)
    (htl : ∀ (j : Fin (n+1)) (c : Fin n), T (lastF n) j (skip (lastF n) c) = 0)
    (htr : ∀ (j : Fin (n+1)) (c : Fin n), T j (lastF n) (skip (lastF n) c) = 0) :
    MulHom T T' (peelL n) := by
  intro x y i
  rw [mv_peelL]
  show ∑ p, ∑ q, x p * y q * T p q (skip (lastF n) i)
    = ∑ a, ∑ b, mv (peelL n) x a * mv (peelL n) y b * T' a b i
  rw [sum_skip (lastF n)]
  have h0 : ∑ q, x (lastF n) * y q * T (lastF n) q (skip (lastF n) i) = 0 :=
    sum_eq_zero (fun q => by rw [htl, rmul_zero])
  rw [h0, CRing.zero_add]
  refine sum_congr (fun a => ?_)
  rw [sum_skip (lastF n), htr, rmul_zero, CRing.zero_add]
  refine sum_congr (fun b => ?_)
  rw [hsk, mv_peelL, mv_peelL]

theorem peelL_onto (n : Nat) : Onto (peelL (K := K) n) := by
  intro z
  refine ⟨fun l => ∑ c, z c * ev (skip (lastF n) c) l, fun i => ?_⟩
  rw [mv_peelL]
  refine (sum_single i _ (fun c hc => ?_)).trans ?_
  · rw [show ev (skip (lastF n) c) (skip (lastF n) i) = (0 : K) from
      ite_eq_right (fun e => hc (skip_inj _ e).symm), rmul_zero]
  · rw [show ev (skip (lastF n) i) (skip (lastF n) i) = (1 : K) from ite_eq_left rfl, rmul_one]

theorem peelL_nil {n : Nat} (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → K) (e : Fin (n+1) → K)
    (he : UnitE T e) (htt : ∀ l, T (lastF n) (lastF n) l = 0) : NilKer T e (peelL n) := by
  intro x hx
  have hx0 : ∀ p, p ≠ lastF n → x p = 0 := by
    intro p hp
    obtain ⟨c, rfl⟩ := skip_surj (lastF n) p hp
    exact (mv_peelL n x c).symm.trans (hx c)
  refine ⟨2, fun l => ?_⟩
  show bil T x (bil T x e) l = 0
  rw [bil_ext T (fun _ => rfl) (fun q => he.2 x q) l]
  show ∑ p, ∑ q, x p * x q * T p q l = 0
  refine (sum_single (lastF n) _ (fun p hp => sum_eq_zero (fun q => by
    rw [hx0 p hp, rzero_mul, rzero_mul]))).trans ?_
  refine (sum_single (lastF n) _ (fun q hq => by rw [hx0 q hq, rmul_zero, rzero_mul])).trans ?_
  show x (lastF n) * x (lastF n) * T (lastF n) (lastF n) l = 0
  rw [htt l, rmul_zero]

theorem peel_last {n : Nat} (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → K) (T' : Fin n → Fin n → Fin n → K)
    (e : Fin (n+1) → K) (hA : Assoc T) (he : UnitE T e)
    (hsk : ∀ a b c : Fin n, T (skip (lastF n) a) (skip (lastF n) b) (skip (lastF n) c) = T' a b c)
    (htl : ∀ (j : Fin (n+1)) (c : Fin n), T (lastF n) j (skip (lastF n) c) = 0)
    (htr : ∀ (j : Fin (n+1)) (c : Fin n), T j (lastF n) (skip (lastF n) c) = 0)
    (htt : ∀ l, T (lastF n) (lastF n) l = 0) {r : Nat} (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil T) r) :
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil T') r' ∧ r' + 2 ≤ r :=
  peel_nil (N := n+1) (d := 1) (m := n) rfl hA he (peelL n) (peelL_hom T T' hsk htl htr)
    (peelL_onto n) (peelL_nil T e he htt) hr

theorem jTK_skip {s k : Nat} (hh : chkHom s k = true) (a b c : Fin (s+k)) :
    jTK K s (k+1) (skip (lastF (s+k)) a) (skip (lastF (s+k)) b) (skip (lastF (s+k)) c) = jTK K s k a b c := by
  show (if jcoefK s (k+1) (skip (lastF (s+k)) a).val (skip (lastF (s+k)) b).val (skip (lastF (s+k)) c).val = true
      then (1 : K) else 0) = if jcoefK s k a.val b.val c.val = true then 1 else 0
  rw [skip_last_val, skip_last_val, skip_last_val,
    beqB_sound (allFin_sound (allFin_sound (allFin_sound hh a) b) c)]

theorem jTK_topL {s k : Nat} (ht : chkTop s k = true) (j : Fin (s+k+1)) (c : Fin (s+k)) :
    jTK K s (k+1) (lastF (s+k)) j (skip (lastF (s+k)) c) = 0 := by
  have h := band_split (allFin_sound (allFin_sound ht j) c)
  show (if jcoefK s (k+1) (s+k) j.val (skip (lastF (s+k)) c).val = true then (1 : K) else 0) = 0
  rw [skip_last_val, bnot_true h.1]
  exact ite_eq_right (fun e => Bool.noConfusion e)

theorem jTK_topR {s k : Nat} (ht : chkTop s k = true) (j : Fin (s+k+1)) (c : Fin (s+k)) :
    jTK K s (k+1) j (lastF (s+k)) (skip (lastF (s+k)) c) = 0 := by
  have h := band_split (allFin_sound (allFin_sound ht j) c)
  show (if jcoefK s (k+1) j.val (s+k) (skip (lastF (s+k)) c).val = true then (1 : K) else 0) = 0
  rw [skip_last_val, bnot_true h.2]
  exact ite_eq_right (fun e => Bool.noConfusion e)

theorem jTK_toptop {s k : Nat} (ht : chkTopTop s k = true) (l : Fin (s+k+1)) :
    jTK K s (k+1) (lastF (s+k)) (lastF (s+k)) l = 0 := by
  show (if jcoefK s (k+1) (s+k) (s+k) l.val = true then (1 : K) else 0) = 0
  rw [bnot_true (allFin_sound ht l)]
  exact ite_eq_right (fun e => Bool.noConfusion e)

theorem j43_peel {r : Nat} (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 3)) r) :
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 2)) r' ∧ r' + 2 ≤ r :=
  peel_last (n := 6) (jTK K 4 3) (jTK K 4 2) (ev ⟨0, Nat.zero_lt_succ 6⟩)
    (jTK_assoc chk_43.1 chk_43.2.1) (jTK_unit chk_43.2.2.1 chk_43.2.2.2 (Nat.zero_lt_succ 6))
    (jTK_skip chk_peel42.1) (jTK_topL chk_peel42.2.1) (jTK_topR chk_peel42.2.1)
    (jTK_toptop chk_peel42.2.2) hr

theorem j44_peel {r : Nat} (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 4)) r) :
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 3)) r' ∧ r' + 2 ≤ r :=
  peel_last (n := 7) (jTK K 4 4) (jTK K 4 3) (ev ⟨0, Nat.zero_lt_succ 7⟩)
    (jTK_assoc chk_44.1 chk_44.2.1) (jTK_unit chk_44.2.2.1 chk_44.2.2.2 (Nat.zero_lt_succ 7))
    (jTK_skip chk_peel43.1) (jTK_topL chk_peel43.2.1) (jTK_topR chk_peel43.2.1)
    (jTK_toptop chk_peel43.2.2) hr

theorem jTK42_eq (a b c : Fin 6) : jTK K 4 2 a b c = jT K 4 a b c := by
  show (if jcoefK 4 2 a.val b.val c.val = true then (1 : K) else 0) = if jcoef 4 a.val b.val c.val = true then 1 else 0
  rw [beqB_sound (allFin_sound (allFin_sound (allFin_sound chk_same42 a) b) c)]

theorem j43_lower_bil {r : Nat} (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 3)) r) : 14 ≤ r := by
  obtain ⟨r', h1, h2⟩ := j43_peel hr
  have h3 : 2 * (4 + 2) ≤ r' := j2_lower_bil 4 (Nat.le_succ 3) (LocalAlgebraRank.ReindexKit.rank_congrT jTK42_eq h1)
  exact Nat.le_trans (Nat.add_le_add_right h3 2) h2

theorem j44_lower_bil {r : Nat} (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 4)) r) : 16 ≤ r := by
  obtain ⟨r', h1, h2⟩ := j44_peel hr
  exact Nat.le_trans (Nat.add_le_add_right (j43_lower_bil h1) 2) h2

theorem mulJK_eq (s k : Nat) (x y : Fin (s+k) → K) (l : Fin (s+k)) :
    mulJK K s k x y l = bil (jTK K s k) x y l := by
  show fsum (fun i => fsum (fun j => x i * y j * jTK K s k i j l))
    = LocalAlgebraRank.Foundations.sum (fun i => LocalAlgebraRank.Foundations.sum (fun j => x i * y j * jTK K s k i j l))
  rw [fsum_eq]
  exact LocalAlgebraRank.Foundations.sum_congr (fun i => fsum_eq _)

theorem rankK_iff (s k r : Nat) :
    LocalAlgebraRank.Js2.BilinRankLE (mulJK K s k) r ↔ LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s k)) r :=
  (rank_iff _ r).trans ⟨fun h => LocalAlgebraRank.Foundations.rank_congr (fun x y l => mulJK_eq s k x y l) h,
    fun h => LocalAlgebraRank.Foundations.rank_congr (fun x y l => (mulJK_eq s k x y l).symm) h⟩

theorem rank43_iff (r : Nat) : LocalAlgebraRank.Js2.BilinRankLE (mulJ43 K) r ↔ LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 3)) r :=
  rankK_iff 4 3 r

theorem rank44_iff (r : Nat) : LocalAlgebraRank.Js2.BilinRankLE (mulJ44 K) r ↔ LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 4)) r :=
  rankK_iff 4 4 r

theorem j43_lower_14 {r : Nat} (hr : LocalAlgebraRank.Js2.BilinRankLE (mulJ43 K) r) : 14 ≤ r :=
  j43_lower_bil ((rank43_iff r).1 hr)

theorem j44_lower_16 {r : Nat} (hr : LocalAlgebraRank.Js2.BilinRankLE (mulJ44 K) r) : 16 ≤ r :=
  j44_lower_bil ((rank44_iff r).1 hr)

end

end LocalAlgebraRank.J4k
