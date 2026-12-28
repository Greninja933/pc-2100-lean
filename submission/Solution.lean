import Mathlib

namespace PC002100

open scoped BigOperators

/-- Column and row on the square torus of side `2 * m`. -/
abbrev Site (m : ℕ) := Fin (2 * m) × Fin (2 * m)

/-- The two Haar-twirl basis elements at each site, identity and swap. -/
abbrev Configuration (m : ℕ) := Site m → Bool

def siteCount (m : ℕ) : ℕ := (2 * m) ^ 2

/-- Matchings cycle through horizontal even, horizontal odd, vertical even, vertical odd.
    The index gives the pair number and the transverse coordinate. -/
def matchingEdge {m : ℕ} (layer : ℕ) (index : Fin m × Fin (2 * m)) :
    Site m × Site m :=
  let start : Fin (2 * m) :=
    ⟨2 * index.1.val + layer % 2, by
      have hi := index.1.isLt
      have hp : layer % 2 < 2 := Nat.mod_lt _ (by decide)
      omega⟩
  let finish : Fin (2 * m) :=
    ⟨(start.val + 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt index.2.isLt)⟩
  if layer % 4 < 2 then
    ((start, index.2), (finish, index.2))
  else
    ((index.2, start), (index.2, finish))

/-- The exact two-site second-moment coefficient from arXiv:2011.12277, Eq. (53). -/
def pairWeight (q : ℕ) (x y x' y' : Bool) : ℚ :=
  if x = y then
    if x' = x ∧ y' = y then 1 else 0
  else if x' = y' then
    (q : ℚ) / ((q : ℚ) ^ 2 + 1)
  else 0

/-- The gates in a layer form a perfect matching, so their coefficients multiply. -/
def layerWeight (q : ℕ) {m : ℕ} (layer : ℕ)
    (before after : Configuration m) : ℚ :=
  ∏ index : Fin m × Fin (2 * m),
    let (u, v) := matchingEdge layer index
    pairWeight q (before u) (before v) (after u) (after v)

/-- Average computational-basis collision probability. At positive depth each site
    belongs to the first Haar matching, so Eq. (55) applies with the product input. -/
def brickworkCollision (q m depth : ℕ) : ℚ :=
  if depth = 0 then 1 else
    (∑ trajectory : Fin (depth + 1) → Configuration m,
      ∏ t : Fin depth, layerWeight q t.val (trajectory t.castSucc) (trajectory t.succ)) /
      ((q : ℚ) + 1) ^ siteCount m

def haarCollision (q n : ℕ) : ℚ :=
  2 / ((q : ℚ) ^ n + 1)

end PC002100


/-!
Finite matching identities for Physics Commons PC-2100.

The spin weights are those of Dalzell, Hunter-Jones and Brandão,
https://arxiv.org/abs/2011.12277, Appendix B. The normalization and
the two overlap tests follow Jacob Damböck, Physics Commons #5918, §2
https://github.com/JD-AI-Research-Labs/physics-commons-pc2100/blob/448c1554368a7fd0bf691da33a27f7afa1d35164/proof.md
-/

namespace PC002100
open scoped BigOperators

abbrev Gate (m : ℕ) := Fin m × Fin (2 * m)
abbrev Pair := Bool × Bool
variable {q m : ℕ}

/-- Test one spin against a prescribed bit, in Damböck's normalization. -/
def ov (q : ℕ) (x b : Bool) : ℚ := if x = b then 1 else 1 / (q : ℚ)

def pw (q : ℕ) (x y : Pair) : ℚ := pairWeight q x.1 x.2 y.1 y.2

lemma pw_nonneg (q : ℕ) (x y : Pair) : 0 ≤ pw q x y := by
  unfold pw pairWeight
  split_ifs <;> positivity

lemma ov_nonneg (q : ℕ) (x b : Bool) : 0 ≤ ov q x b := by
  unfold ov
  split <;> positivity

lemma pair_mass (q : ℕ) (x : Pair) :
    (∑ y : Pair, pw q x y) =
      if x.1 = x.2 then 1 else 2 * (q : ℚ) / ((q : ℚ)^2 + 1) := by
  rcases x with ⟨a,b⟩
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases a <;> cases b <;> simp [pw, pairWeight] <;> ring

lemma alpha_bound (hq : 2 ≤ q) : 2 * (q : ℚ) / ((q : ℚ)^2 + 1) ≤ 4/5 := by
  have h : 2 ≤ (q : ℚ) := by exact_mod_cast hq
  apply (div_le_iff₀ (by positivity : (0:ℚ) < (q:ℚ)^2 + 1)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * (q:ℚ) - 1 by linarith)]

lemma pair_sub (hq : 2 ≤ q) (x : Pair) : (∑ y : Pair, pw q x y) ≤ 1 := by
  rw [pair_mass]
  split
  · exact le_rfl
  · exact (alpha_bound hq).trans (by norm_num)

lemma pair_preserve (hq : 2 ≤ q) (x : Pair) (b : Bool) :
    (∑ y : Pair, pw q x y * (ov q y.1 b * ov q y.2 b)) =
      ov q x.1 b * ov q x.2 b := by
  have h : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  rcases x with ⟨a,c⟩
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases a <;> cases c <;> cases b <;> simp [pw, pairWeight, ov] <;>
    field_simp <;> ring

lemma card_sites (m : ℕ) : Fintype.card (Site m) = siteCount m := by
  simp [Site, siteCount, pow_two]

def port (t : ℕ) (k : Gate m × Bool) : Site m :=
  if k.2 then (matchingEdge t k.1).2 else (matchingEdge t k.1).1

private lemma finish_eq (a N : ℕ) (ha : a < N) :
    (a + 1) % N = if a + 1 < N then a + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show a + 1 = N by omega, Nat.mod_self]

end PC002100

namespace PC002100
variable {q m : ℕ}

private lemma pos_inj (t : ℕ) (i j : Fin m) (a b : Bool)
    (h : (if a then (2 * i.val + t % 2 + 1) % (2 * m) else 2 * i.val + t % 2) =
         (if b then (2 * j.val + t % 2 + 1) % (2 * m) else 2 * j.val + t % 2)) :
    i = j ∧ a = b := by
  rw [finish_eq _ _ (by omega), finish_eq _ _ (by omega)] at h
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    (try split_ifs at h) <;> simp [Fin.ext_iff] <;> omega

lemma port_bijective (t : ℕ) : Function.Bijective (port (m := m) t) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨i,u⟩,a⟩ ⟨⟨j,v⟩,b⟩ h
    have hx := congrArg (fun p : Site m => p.1.val) h
    have hy := congrArg (fun p : Site m => p.2.val) h
    by_cases ht : t % 4 < 2
    · have hp := pos_inj t i j a b (by
        cases a <;> cases b <;> simpa [port, matchingEdge, ht] using hx)
      obtain ⟨rfl,rfl⟩ := hp
      have hu : u.val = v.val := by cases a <;> simpa [port, matchingEdge, ht] using hy
      rw [Fin.ext hu]
    · have hp := pos_inj t i j a b (by
        cases a <;> cases b <;> simpa [port, matchingEdge, ht] using hy)
      obtain ⟨rfl,rfl⟩ := hp
      have hu : u.val = v.val := by cases a <;> simpa [port, matchingEdge, ht] using hx
      rw [Fin.ext hu]
  · simp [Gate, Site]
    ring

noncomputable def ports (m t : ℕ) : Gate m × Bool ≃ Site m :=
  Equiv.ofBijective _ (port_bijective t)

def bits (t : ℕ) (x : Configuration m) (i : Gate m) : Pair :=
  (x (matchingEdge t i).1, x (matchingEdge t i).2)

lemma prod_ports (t : ℕ) (f : Site m → ℚ) :
    (∏ v, f v) = ∏ i : Gate m, f (matchingEdge t i).1 * f (matchingEdge t i).2 := by
  rw [← (ports m t).prod_comp f, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool, mul_comm]
  rfl

lemma bits_bijective (t : ℕ) : Function.Bijective (bits (m := m) t) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    funext v
    obtain ⟨⟨i,b⟩,rfl⟩ := (port_bijective t).surjective v
    have hi := congrFun h i
    cases b
    · exact congrArg Prod.fst hi
    · exact congrArg Prod.snd hi
  · simp only [Configuration, Site, Gate, Pair, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    rw [show 2 * 2 = (2:ℕ)^2 by decide, ← pow_mul]
    congr 1
    ring

lemma sum_bits (t : ℕ) (f : Gate m → Pair → ℚ) :
    (∑ y : Configuration m, ∏ i : Gate m, f i (bits t y i)) =
      ∏ i : Gate m, ∑ u : Pair, f i u := by
  classical
  rw [Fintype.prod_sum]
  exact (Equiv.ofBijective _ (bits_bijective (m := m) t)).sum_comp (fun y => ∏ i, f i (y i))

lemma layer_nonneg (q t : ℕ) (x y : Configuration m) : 0 ≤ layerWeight q t x y :=
  Finset.prod_nonneg fun i _ => pw_nonneg q (bits t x i) (bits t y i)

lemma prod_bound {ι : Type} {s : Finset ι} {f g : ι → ℚ}
    (hp : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hb i) ih (Finset.prod_nonneg fun j _ => hp j) ((hp i).trans (hb i))

lemma layer_sub (hq : 2 ≤ q) (t : ℕ) (x : Configuration m) :
    (∑ y, layerWeight q t x y) ≤ 1 := by
  change (∑ y, ∏ i, pw q (bits t x i) (bits t y i)) ≤ 1
  rw [sum_bits t (fun i => pw q (bits t x i))]
  have h := prod_bound (s := Finset.univ) (f := fun i => ∑ u, pw q (bits t x i) u)
    (g := fun _ => 1) (fun i => Finset.sum_nonneg fun u _ => pw_nonneg q (bits t x i) u)
    (fun i => pair_sub hq (bits t x i))
  simpa only [Finset.prod_const_one] using h

end PC002100

/- Exact positive spin expansion from the trajectory sum, following §2 of #5918. -/
namespace PC002100
variable {q m : ℕ}

def scale (q m : ℕ) : ℚ := ((q : ℚ) / (q+1)) ^ siteCount m

def coeff (q m : ℕ) : ℕ → Configuration m → ℚ
  | 0, _ => scale q m
  | d+1, y => ∑ x, coeff q m d x * layerWeight q d x y

lemma coeff_nonneg (q d : ℕ) (y : Configuration m) : 0 ≤ coeff q m d y := by
  induction d generalizing y with
  | zero => simp only [coeff, scale]; positivity
  | succ d ih =>
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (layer_nonneg _ _ _ _)

lemma transfer (q d : ℕ) (F : Configuration m → ℚ) :
    (∑ y, coeff q m (d+1) y * F y) =
      ∑ x, coeff q m d x * ∑ y, layerWeight q d x y * F y := by
  simp only [coeff, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]

def weight (q : ℕ) {d : ℕ} (p : Fin (d + 1) → Configuration m) : ℚ :=
  ∏ t : Fin d, layerWeight q t.val (p t.castSucc) (p t.succ)

lemma weight_snoc {d : ℕ} (q : ℕ) (p : Fin (d+1) → Configuration m) (y : Configuration m) :
    weight (d := d+1) q (Fin.snoc (α := fun _ => Configuration m) p y) =
      weight q p * layerWeight q d (p (Fin.last d)) y := by
  unfold weight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc, Fin.succ_last,
             Fin.snoc_last, Fin.val_last]

lemma traj_split (q d : ℕ) (F : Configuration m → ℚ) :
    (∑ p : Fin (d+2) → Configuration m, weight q p * F (p (Fin.last (d+1)))) =
    ∑ p : Fin (d+1) → Configuration m, weight q p *
      ∑ y, layerWeight q d (p (Fin.last d)) y * F y := by
  rw [← (Fin.snocEquiv (fun _ : Fin (d+2) => Configuration m)).sum_comp
    (fun p => weight q p * F (p (Fin.last (d+1)))), Fintype.sum_prod_type_right]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro y _
  change weight q (Fin.snoc (α := fun _ : Fin (d+2) => Configuration m) p y) * F y = _
  rw [weight_snoc, mul_assoc]

lemma traj_eq (q d : ℕ) (F : Configuration m → ℚ) :
    (∑ x, coeff q m d x * F x) =
    scale q m * ∑ p : Fin (d+1) → Configuration m, weight q p * F (p (Fin.last d)) := by
  induction d generalizing F with
  | zero =>
    rw [← (Fin.snocEquiv (fun _ : Fin 1 => Configuration m)).sum_comp
      (fun p => weight q p * F (p (Fin.last 0))), Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last]
    simp [weight, coeff, Finset.mul_sum]
  | succ d ih =>
    rw [transfer, traj_split]
    exact ih _

lemma total_eq (q m d : ℕ) (hd : 0 < d) :
    (∑ x, coeff q m d x) = (q:ℚ)^siteCount m * brickworkCollision q m d := by
  have h := traj_eq q d (fun _ : Configuration m => (1:ℚ))
  simp only [mul_one] at h
  rw [h, brickworkCollision, ite_eq_right hd.ne', scale, div_pow, div_mul_eq_mul_div,
    ← mul_div_assoc]
  rfl

end PC002100

/- Overlap invariants and prefix control. Based on §§2 and 4 of Jacob Damböck, #5918. -/
namespace PC002100
variable {m q : ℕ}

def gram (q : ℕ) (x z : Configuration m) : ℚ :=
  ∏ v, ov q (x v) (z v)

def pg (q : ℕ) (x z : Pair) : ℚ := ov q x.1 z.1 * ov q x.2 z.2

lemma gram_pairs (q t : ℕ) (x z : Configuration m) :
    gram q x z = ∏ i, pg q (bits t x i) (bits t z i) :=
  prod_ports t (fun v => ov q (x v) (z v))

lemma gram_nonneg (q : ℕ) (x z : Configuration m) : 0 ≤ gram q x z :=
  Finset.prod_nonneg fun _ _ => ov_nonneg _ _ _

lemma gram_symm (q : ℕ) (x z : Configuration m) : gram q x z = gram q z x := by
  simp [gram, ov, eq_comm]

lemma pair_adjoint (hq : 2 ≤ q) (x z : Pair) :
    (∑ y, pw q x y * pg q y z) = ∑ y, pw q z y * pg q y x := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  rcases x with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [pg, pw, pairWeight, ov] <;> field_simp <;> ring

lemma layer_gram (q t : ℕ) (x z : Configuration m) :
    (∑ y, layerWeight q t x y * gram q y z) =
    ∏ i, ∑ b, pw q (bits t x i) b * pg q b (bits t z i) := by
  simp only [gram_pairs q t, layerWeight, ← Finset.prod_mul_distrib]
  exact sum_bits t (fun i b => pw q (bits t x i) b * pg q b (bits t z i))

lemma layer_adjoint (hq : 2 ≤ q) (t : ℕ) (x z : Configuration m) :
    (∑ y, layerWeight q t x y * gram q y z) =
      ∑ y, layerWeight q t z y * gram q y x := by
  rw [layer_gram, layer_gram]
  exact Finset.prod_congr rfl (fun i _ => pair_adjoint hq _ _)

lemma layer_const (hq : 2 ≤ q) (t : ℕ) (x : Configuration m) (b : Bool) :
    (∑ y, layerWeight q t x y * gram q y (fun _ => b)) =
      gram q x (fun _ => b) := by
  rw [layer_gram, gram_pairs q t]
  exact Finset.prod_congr rfl (fun i _ => pair_preserve hq (bits t x i) b)

lemma init_gram (hq : 2 ≤ q) (z : Configuration m) :
    (∑ x, coeff q m 0 x * gram q x z) = 1 := by
  have h : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  simp only [coeff, scale, gram, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun v b => ov q b (z v)), ← card_sites m,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro v _
  rw [Fintype.sum_bool]
  cases z v <;> simp [ov] <;> field_simp
  ring

end PC002100

namespace PC002100
variable {m q : ℕ}

lemma coeff_const (hq : 2 ≤ q) (m d : ℕ) (b : Bool) :
    (∑ x, coeff q m d x * gram q x (fun _ => b)) = 1 := by
  induction d with
  | zero => exact init_gram hq _
  | succ d ih =>
    rw [transfer]
    simp_rw [layer_const hq]
    exact ih

lemma coeff_gram (hq : 2 ≤ q) (d : ℕ) (z : Configuration m) :
    (∑ x, coeff q m d x * gram q x z) ≤ 1 := by
  induction d generalizing z with
  | zero => exact (init_gram hq z).le
  | succ d ih =>
    rw [transfer]
    simp_rw [layer_adjoint hq d _ z]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum ?_) (layer_sub hq d z)
    intro y _
    calc
      _ = layerWeight q d z y * ∑ x, coeff q m d x * gram q x y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [gram_symm q y x]
        ring
      _ ≤ _ := mul_le_of_le_one_right (layer_nonneg _ _ _ _) (ih y)

lemma coeff_bound (hq : 2 ≤ q) (d : ℕ) (z : Configuration m) : coeff q m d z ≤ 1 := by
  have h := Finset.single_le_sum (f := fun x => coeff q m d x * gram q x z)
    (fun i _ => mul_nonneg (coeff_nonneg q d i) (gram_nonneg _ _ _)) (Finset.mem_univ z)
  simpa only [show gram q z z = 1 by simp [gram, ov], mul_one] using h.trans (coeff_gram hq d z)

end PC002100

/- The two-distinguished-overlaps identity in §2 (2) of Damböck, #5918. -/
namespace PC002100
variable {q m : ℕ}

lemma total_step (hq : 2 ≤ q) (m d : ℕ) :
    (∑ x, coeff q m (d+1) x) ≤ ∑ x, coeff q m d x := by
  have h := transfer q d (fun _ : Configuration m => (1:ℚ))
  simp only [mul_one] at h
  rw [h]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_of_le_one_right (coeff_nonneg _ _ _) (layer_sub hq d x)

lemma initial_total (hq : 2 ≤ q) (m : ℕ) :
    (∑ x, coeff q m 0 x) ≤ (q:ℚ)^siteCount m := by
  have h : 2 ≤ (q:ℚ) := by exact_mod_cast hq
  simp only [coeff, scale, Finset.sum_const, Finset.card_univ, Configuration,
    Fintype.card_fun, Fintype.card_bool, card_sites, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

lemma collision_step (hq : 2 ≤ q) (m d : ℕ) :
    brickworkCollision q m (d+1) ≤ brickworkCollision q m d := by
  have h : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  apply le_of_mul_le_mul_left _ (pow_pos h (siteCount m))
  rw [← total_eq _ _ _ (by omega)]
  refine (total_step hq m d).trans ?_
  by_cases hd : 0 < d
  · exact (total_eq q m d hd).le
  · have : d = 0 := by omega
    subst d
    simpa [brickworkCollision] using initial_total hq m

lemma collision_antitone (hq : 2 ≤ q) (m : ℕ) : Antitone (brickworkCollision q m) :=
  antitone_nat_of_succ_le (collision_step hq m)

def residual (q : ℕ) (x : Configuration m) : ℚ :=
  (1 - gram q x (fun _ => false)) * (1 - gram q x (fun _ => true))

lemma gram_product (q : ℕ) (x : Configuration m) :
    gram q x (fun _ => false) * gram q x (fun _ => true) =
      1 / (q:ℚ)^siteCount m := by
  unfold gram
  rw [← Finset.prod_mul_distrib]
  have h (i : Site m) : ov q (x i) false * ov q (x i) true = 1 / (q:ℚ) := by
    cases x i <;> simp [ov]
  simp only [h, Finset.prod_const, Finset.card_univ, card_sites, div_pow, one_pow]

lemma excess_identity (hq : 2 ≤ q) (m d : ℕ) (hd : 0 < d) :
    (∑ x, coeff q m d x * residual q x) =
      ((q:ℚ)^siteCount m + 1) * brickworkCollision q m d - 2 := by
  have h : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  calc
    _ = ∑ x, ((coeff q m d x + coeff q m d x * (1 / (q:ℚ)^siteCount m)) -
        coeff q m d x * gram q x (fun _ => false) - coeff q m d x * gram q x (fun _ => true)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [residual, ← gram_product q x]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, coeff_const hq, coeff_const hq, total_eq q m d hd]
      field_simp
      ring

end PC002100

namespace PC002100
variable {q m : ℕ}

lemma ov_le (hq : 2 ≤ q) (x b : Bool) : ov q x b ≤ 1 := by
  have h : 2 ≤ (q:ℚ) := by exact_mod_cast hq
  unfold ov
  split
  · exact le_rfl
  · rw [div_le_iff₀ (by linarith : 0 < (q:ℚ))]
    linarith

lemma gram_le (hq : 2 ≤ q) (x z : Configuration m) : gram q x z ≤ 1 := by
  have h := prod_bound (s := Finset.univ) (f := fun v => ov q (x v) (z v)) (g := fun _ => 1)
    (fun _ => ov_nonneg _ _ _) (fun _ => ov_le hq _ _)
  simpa only [gram, Finset.prod_const_one] using h

lemma residual_nonneg (hq : 2 ≤ q) (x : Configuration m) : 0 ≤ residual q x :=
  mul_nonneg (sub_nonneg.mpr (gram_le hq _ _)) (sub_nonneg.mpr (gram_le hq _ _))

lemma haar_lower (hq : 2 ≤ q) (m d : ℕ) (hd : 0 < d) :
    haarCollision q (siteCount m) ≤ brickworkCollision q m d := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun (x : Configuration m) _ => mul_nonneg (coeff_nonneg q d x) (residual_nonneg hq x))
  rw [excess_identity hq m d hd] at h
  rw [haarCollision, div_le_iff₀ (by positivity), mul_comm]
  exact sub_nonneg.mp h

def varying (x : Configuration m) : Prop :=
  x ≠ (fun _ => false) ∧ x ≠ (fun _ => true)

noncomputable def surviving (q m d : ℕ) : ℚ := by
  classical
  exact ∑ x : Configuration m, if varying x then coeff q m d x else 0

lemma excess_le (hq : 2 ≤ q) (m d : ℕ) (hd : 0 < d) :
    ((q:ℚ)^siteCount m + 1) * brickworkCollision q m d - 2 ≤ surviving q m d := by
  classical
  rw [← excess_identity hq m d hd, surviving]
  apply Finset.sum_le_sum
  intro x _
  split
  · apply mul_le_of_le_one_right (coeff_nonneg _ _ _)
    unfold residual
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (gram_le hq _ _))
        (sub_le_self 1 (gram_nonneg _ _ _))).trans (sub_le_self _ (gram_nonneg _ _ _))
  · rename_i h
    unfold varying at h
    rw [not_and_or, not_not, not_not] at h
    rcases h with rfl | rfl <;> simp [residual, gram, ov]

lemma collision_of_surviving (hq : 2 ≤ q) {d D : ℕ} (hd : 0 < d) (hle : d ≤ D)
    (h : surviving q m d ≤ 2) :
    brickworkCollision q m D ≤ 2 * haarCollision q (siteCount m) := by
  refine (collision_antitone hq m hle).trans ?_
  have he := (excess_le hq m d hd).trans h
  rw [haarCollision, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  linarith

end PC002100

/- A finite-kernel version of Jacob Damböck's cone contraction (#5918, §§3–4).
   The full space of configurations stays fixed. Inactive sites carry prescribed
   spins. This avoids identifying a different finite product space at each cut. -/

namespace PC002100
variable {q m : ℕ}

/-- Keep an active spin. On removal pay its overlap and store the prescribed spin. -/
def pin (q : ℕ) (active b x z : Bool) : ℚ :=
  if active then (if z = x then 1 else 0)
  else (if z = b then ov q x b else 0)

def pins (q : ℕ) (s b x z : Pair) : ℚ :=
  pin q s.1 b.1 x.1 z.1 * pin q s.2 b.2 x.2 z.2

def clamp (q : ℕ) (s b x z : Configuration m) : ℚ :=
  ∏ v, pin q (s v) (b v) (x v) (z v)

def cutMass (q d : ℕ) (s b z : Configuration m) : ℚ :=
  ∑ x, coeff q m d x * clamp q s b x z

lemma pin_nonneg (q : ℕ) (a b x z : Bool) : 0 ≤ pin q a b x z := by
  unfold pin
  split_ifs <;> first | exact ov_nonneg _ _ _ | norm_num

lemma pin_le (q : ℕ) (a b x z : Bool) : pin q a b x z ≤ ov q x z := by
  unfold pin
  split_ifs with ha hz hz
  · rw [hz]; simp [ov]
  · exact ov_nonneg _ _ _
  · rw [hz]
  · exact ov_nonneg _ _ _

lemma clamp_nonneg (q : ℕ) (s b x z : Configuration m) : 0 ≤ clamp q s b x z :=
  Finset.prod_nonneg fun _ _ => pin_nonneg _ _ _ _ _

lemma clamp_le (q : ℕ) (s b x z : Configuration m) : clamp q s b x z ≤ gram q x z :=
  prod_bound (fun _ => pin_nonneg _ _ _ _ _) (fun _ => pin_le _ _ _ _ _)

lemma cut_bound (hq : 2 ≤ q) (d : ℕ) (s b z : Configuration m) : cutMass q d s b z ≤ 1 :=
  le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (clamp_le q s b x z) (coeff_nonneg q d x)) (coeff_gram hq d z)

lemma clamp_pairs (q t : ℕ) (s b x z : Configuration m) :
    clamp q s b x z = ∏ i, pins q (bits t s i) (bits t b i) (bits t x i) (bits t z i) :=
  prod_ports t (fun v => pin q (s v) (b v) (x v) (z v))

def kept (q : ℕ) (s b x z : Pair) : ℚ :=
  ∑ y, pw q x y * pins q s b y z

def cutStep (q t : ℕ) (s b x z : Configuration m) : ℚ :=
  ∑ y, layerWeight q t x y * clamp q s b y z

lemma step_pairs (q t : ℕ) (s b x z : Configuration m) :
    cutStep q t s b x z =
      ∏ i, kept q (bits t s i) (bits t b i) (bits t x i) (bits t z i) := by
  simp only [cutStep, clamp_pairs q t, layerWeight, ← Finset.prod_mul_distrib]
  exact sum_bits t (fun i y =>
    pw q (bits t x i) y * pins q (bits t s i) (bits t b i) y (bits t z i))

end PC002100

namespace PC002100
variable {q m : ℕ}

def fits (r s b : Pair) : Prop :=
  r = (true,true) ∨ (r = (false,false) ∧ s = (false,false) ∧ b.1 = b.2)

lemma pins_off (q : ℕ) (b x z : Pair) :
    pins q (false,false) b x z = if z = b then pg q x b else 0 := by
  simp only [pins, pin, Bool.false_eq_true, ↓reduceIte, pg, Prod.ext_iff]
  split_ifs <;> simp_all

lemma pins_on (q : ℕ) (b x z : Pair) :
    pins q (true,true) b x z = if z = x then 1 else 0 := by
  simp only [pins, pin, ↓reduceIte, Prod.ext_iff]
  split_ifs <;> simp_all

lemma kept_off (hq : 2 ≤ q) (b : Bool) (x z : Pair) :
    kept q (false,false) (b,b) x z = if z = (b,b) then pg q x (b,b) else 0 := by
  unfold kept
  simp_rw [pins_off]
  split
  · exact pair_preserve hq x b
  · simp

lemma pair_contraction (hq : 2 ≤ q) (r s b x z : Pair) (h : fits r s b) :
    (∑ a, pins q r b x a * kept q s b a z) = kept q s b x z := by
  rcases h with rfl | ⟨rfl,rfl,hb⟩
  · simp [pins_on]
  · rcases b with ⟨b,c⟩
    change b = c at hb
    subst c
    simp only [pins_off, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [kept_off hq, kept_off hq]
    split <;> simp [pg, ov]

end PC002100

namespace PC002100
variable {q m : ℕ}

def compatible (t : ℕ) (r s b : Configuration m) : Prop :=
  ∀ i, fits (bits t r i) (bits t s i) (bits t b i)

lemma layer_contraction (hq : 2 ≤ q) (t : ℕ) (r s b x z : Configuration m)
    (h : compatible t r s b) :
    (∑ a, clamp q r b x a * cutStep q t s b a z) = cutStep q t s b x z := by
  simp only [step_pairs, clamp_pairs q t, ← Finset.prod_mul_distrib]
  rw [sum_bits t (fun i u => pins q (bits t r i) (bits t b i) (bits t x i) u *
    kept q (bits t s i) (bits t b i) u (bits t z i))]
  exact Finset.prod_congr rfl fun i _ => pair_contraction hq _ _ _ _ _ (h i)

lemma cut_update (hq : 2 ≤ q) (t : ℕ) (r s b z : Configuration m)
    (h : compatible t r s b) :
    cutMass q (t+1) s b z = ∑ a, cutMass q t r b a * cutStep q t s b a z := by
  unfold cutMass
  rw [transfer]
  change (∑ x, coeff q m t x * cutStep q t s b x z) = _
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun a x => coeff q m t x * (clamp q r b x a * cutStep q t s b a z))]
  simp_rw [← Finset.mul_sum, layer_contraction hq t r s b _ z h]

end PC002100

/- Backward influence sets and the exact restricted trajectory sum from #5918 §4. -/
namespace PC002100
variable {m q : ℕ}

/-- Grow a set backwards by one matching. -/
noncomputable def grow (t : ℕ) (s : Configuration m) (v : Site m) : Bool :=
  let i := ((ports m t).symm v).1
  (bits t s i).1 || (bits t s i).2

lemma grow_port (t : ℕ) (s : Configuration m) (i : Gate m) (b : Bool) :
    grow t s (port t (i,b)) = ((bits t s i).1 || (bits t s i).2) := by
  change grow t s (ports m t (i,b)) = _
  simp [grow]

lemma grow_bits (t : ℕ) (s : Configuration m) (i : Gate m) :
    bits t (grow t s) i =
    ((bits t s i).1 || (bits t s i).2, (bits t s i).1 || (bits t s i).2) :=
  Prod.ext (grow_port t s i false) (grow_port t s i true)

lemma grow_mem (t : ℕ) (s : Configuration m) (v : Site m) (h : s v = true) :
    grow t s v = true := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (port_bijective t).surjective v
  rw [grow_port, Bool.or_eq_true]
  cases b
  · exact Or.inl h
  · exact Or.inr h

noncomputable def reach (s : Configuration m) (t : ℕ) : ℕ → Configuration m
  | 0 => s
  | d+1 => grow t (reach s (t+1) d)

lemma reach_mem (s : Configuration m) (t d : ℕ) (v : Site m) (hv : s v = true) :
    reach s t d v = true := by
  induction d generalizing t with
  | zero => exact hv
  | succ d ih => exact grow_mem _ _ _ (ih _)

/-- Every edge missing the final region has a common prescribed spin. -/
def exterior (s b : Configuration m) : Prop :=
  ∀ t i, s (matchingEdge t i).1 = false → s (matchingEdge t i).2 = false →
    b (matchingEdge t i).1 = b (matchingEdge t i).2

lemma reach_ok {s b : Configuration m} (hb : exterior s b) (t d : ℕ) :
    compatible t (reach s t (d+1)) (reach s (t+1) d) b := by
  intro i
  rw [reach, grow_bits]
  generalize hx : bits t (reach s (t+1) d) i = x
  rcases x with ⟨a,c⟩
  cases a <;> cases c
  · right
    refine ⟨rfl,rfl,hb t i ?_ ?_⟩
    · by_contra hn
      have e := congrArg Prod.fst hx
      exact Bool.noConfusion ((reach_mem s (t+1) d _ (Bool.eq_true_of_not_eq_false hn)).symm.trans e)
    · by_contra hn
      have e := congrArg Prod.snd hx
      exact Bool.noConfusion ((reach_mem s (t+1) d _ (Bool.eq_true_of_not_eq_false hn)).symm.trans e)
  all_goals left; rfl

noncomputable def walk (q : ℕ) (s b : Configuration m) (t : ℕ) :
    ℕ → Configuration m → Configuration m → ℚ
  | 0, x, z => if z = x then 1 else 0
  | k+1, x, z =>
    ∑ y, cutStep q t (reach s (t+1) k) b x y * walk q s b (t+1) k y z

lemma cone_sum (hq : 2 ≤ q) {s b : Configuration m} (hb : exterior s b)
    (t k : ℕ) (z : Configuration m) :
    cutMass q (t+k) s b z =
    ∑ x, cutMass q t (reach s t k) b x * walk q s b t k x z := by
  induction k generalizing t with
  | zero => simp [walk, reach]
  | succ k ih =>
    rw [show t + (k+1) = t+1+k by omega, ih (t+1)]
    simp_rw [cut_update hq t _ _ b _ (reach_ok hb t k)]
    simp only [walk, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

end PC002100

/- Initial state, domination of exact words, and row estimates for #5918 §4. -/
namespace PC002100
variable {q m : ℕ}

lemma pin_sum (hq : 2 ≤ q) (a b x : Bool) : (∑ z, pin q a b x z) ≤ 1 := by
  cases a
  · simpa [pin] using ov_le hq x b
  · simp [pin]

lemma clamp_sub (hq : 2 ≤ q) (s b x : Configuration m) :
    (∑ z, clamp q s b x z) ≤ 1 := by
  unfold clamp
  rw [← Fintype.prod_sum (fun v z => pin q (s v) (b v) (x v) z)]
  have h := prod_bound (s := Finset.univ) (f := fun v => ∑ z, pin q (s v) (b v) (x v) z)
    (g := fun _ => 1) (fun _ => Finset.sum_nonneg fun _ _ => pin_nonneg _ _ _ _ _)
    (fun _ => pin_sum hq _ _ _)
  simpa only [Finset.prod_const_one] using h

lemma cut_nonneg (q t : ℕ) (s b z : Configuration m) : 0 ≤ cutMass q t s b z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (coeff_nonneg _ _ _) (clamp_nonneg _ _ _ _ _)

lemma step_nonneg (q t : ℕ) (s b x z : Configuration m) : 0 ≤ cutStep q t s b x z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (layer_nonneg _ _ _ _) (clamp_nonneg _ _ _ _ _)

lemma step_sub (hq : 2 ≤ q) (t : ℕ) (s b x : Configuration m) :
    (∑ z, cutStep q t s b x z) ≤ ∑ y, layerWeight q t x y := by
  unfold cutStep
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (layer_nonneg _ _ _ _) (clamp_sub hq _ _ _)

lemma walk_nonneg (q : ℕ) (s b : Configuration m) (t k : ℕ) (x z : Configuration m) :
    0 ≤ walk q s b t k x z := by
  induction k generalizing x t with
  | zero => rw [walk]; split <;> norm_num
  | succ k ih =>
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (step_nonneg _ _ _ _ _ _) (ih _ _)

lemma walk_sub (hq : 2 ≤ q) (s b : Configuration m) (t k : ℕ) (x : Configuration m) :
    (∑ z, walk q s b t k x z) ≤ 1 := by
  induction k generalizing x t with
  | zero => simp [walk]
  | succ k ih =>
    simp only [walk]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum ?_) ((step_sub hq t (reach s (t+1) k) b x).trans
      (layer_sub hq _ _))
    intro y _
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (step_nonneg _ _ _ _ _ _) (ih _ _)

def agrees (s b z : Configuration m) : Prop := ∀ v, s v = false → z v = b v

lemma cut_dominates (q t : ℕ) {s b z : Configuration m} (h : agrees s b z) :
    coeff q m t z ≤ cutMass q t s b z := by
  have hc : clamp q s b z z = 1 := by
    apply Finset.prod_eq_one
    intro v _
    cases ha : s v with
    | false => simp [pin, h v ha, ov]
    | true => simp [pin]
  have hle := Finset.single_le_sum (f := fun x => coeff q m t x * clamp q s b x z)
    (fun _ _ => mul_nonneg (coeff_nonneg _ _ _) (clamp_nonneg _ _ _ _ _)) (Finset.mem_univ z)
  rw [hc, mul_one] at hle
  exact hle

lemma init_site (hq : 2 ≤ q) (a b z : Bool) :
    (q:ℚ)/(q+1) * (∑ x, pin q a b x z) =
      if a then (q:ℚ)/(q+1) else if z = b then 1 else 0 := by
  have h : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> cases z <;> simp [pin, ov] <;> field_simp
  ring

lemma cut_initial (hq : 2 ≤ q) (s b z : Configuration m) :
    cutMass q 0 s b z = ∏ v, if s v then (q:ℚ)/(q+1) else if z v = b v then 1 else 0 := by
  simp only [cutMass, coeff, scale, clamp, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun v x => pin q (s v) (b v) x (z v)), ← card_sites m,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => init_site hq _ _ _

end PC002100

/- A direct row estimate for a complete cycle.
   Each genuine or virtual change can affect at most one edge per later layer.
   This is the local accounting in #5918 §5, here used before summing the paths. -/
namespace PC002100
variable {q m : ℕ}

def diff (x y : Bool) : ℕ := if x = y then 0 else 1

def dist (x y : Configuration m) : ℕ := ∑ v, diff (x v) (y v)
def defects (t : ℕ) (x : Configuration m) : ℕ :=
  ∑ i, diff (bits t x i).1 (bits t x i).2

def budget (t : ℕ) (x : Configuration m) : ℕ → ℕ
  | 0 => 0
  | k+1 => defects t x + budget (t+1) x k

lemma dist_pairs (t : ℕ) (x y : Configuration m) :
    dist x y = ∑ i, (diff (bits t x i).1 (bits t y i).1 +
      diff (bits t x i).2 (bits t y i).2) := by
  unfold dist
  rw [← (ports m t).sum_comp (fun v => diff (x v) (y v)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool, add_comm]
  rfl

lemma defects_le (t : ℕ) (x y : Configuration m) :
    defects t x ≤ defects t y + dist x y := by
  rw [dist_pairs t]
  unfold defects
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  generalize bits t x i = u
  generalize bits t y i = v
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma budget_le (t k : ℕ) (x y : Configuration m) :
    budget t x k ≤ budget t y k + k * dist x y := by
  induction k generalizing t with
  | zero => simp [budget]
  | succ k ih =>
    rw [budget, budget, Nat.succ_mul]
    have ht := defects_le t x y
    have hs := ih (t+1)
    omega

lemma dist_triangle (x y z : Configuration m) : dist x z ≤ dist x y + dist y z := by
  unfold dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  cases x v <;> cases y v <;> cases z v <;> decide

def decay : ℚ := 19/20
lemma decay_pos : 0 < decay := by norm_num [decay]
lemma decay_le : decay ≤ 1 := by norm_num [decay]

lemma pin_toll (hq : 2 ≤ q) (a b x : Bool) :
    (∑ z, pin q a b x z / decay ^ (3 * diff x z)) ≤ 1 := by
  have h : 2 ≤ (q:ℚ) := by exact_mod_cast hq
  have hu := (div_le_iff₀ (by linarith : (0:ℚ) < q)).2 (show (1:ℚ) ≤ 1/2 * q by linarith)
  rw [one_div] at hu
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> cases x <;> norm_num [pin, ov, diff, decay] <;> linarith

lemma pair_toll (hq : 2 ≤ q) (x : Pair) :
    (∑ y, pw q x y / decay ^ (3 * (diff x.1 y.1 + diff x.2 y.2))) ≤
      decay ^ diff x.1 x.2 := by
  have h := alpha_bound hq
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [pw, pairWeight, diff, decay] <;>
    rw [mul_div_assoc] at h <;> linarith

end PC002100

namespace PC002100
variable {q m : ℕ}

lemma toll_pos (k : ℕ) : 0 < decay ^ (3 * k) := pow_pos decay_pos _

lemma toll_mono {u v : ℕ} (h : u ≤ v) :
    decay ^ v ≤ decay ^ u := pow_le_pow_of_le_one decay_pos.le decay_le h

lemma clamp_toll (hq : 2 ≤ q) (s b x : Configuration m) :
    (∑ z, clamp q s b x z / decay ^ (3 * dist x z)) ≤ 1 := by
  let f := fun (i : Site m) z => pin q (s i) (b i) (x i) z / decay ^ (3 * diff (x i) z)
  have h := prod_bound (s := Finset.univ) (f := fun i => ∑ z, f i z) (g := fun _ => 1)
    (fun i => Finset.sum_nonneg fun z _ =>
      div_nonneg (pin_nonneg _ _ _ _ _) (toll_pos _).le) (fun i => pin_toll hq _ _ _)
  rw [Finset.prod_const_one, Fintype.prod_sum] at h
  simpa only [f, Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum,
    clamp, dist, Finset.mul_sum] using h

lemma layer_toll (hq : 2 ≤ q) (t : ℕ) (x : Configuration m) :
    (∑ y, layerWeight q t x y / decay ^ (3 * dist x y)) ≤ decay ^ defects t x := by
  let f := fun (i : Gate m) (y : Pair) => pw q (bits t x i) y /
    decay ^ (3 * (diff (bits t x i).1 y.1 + diff (bits t x i).2 y.2))
  have h := prod_bound (s := Finset.univ) (f := fun i => ∑ y, f i y)
    (g := fun i => decay ^ diff (bits t x i).1 (bits t x i).2)
    (fun i => Finset.sum_nonneg fun y _ =>
      div_nonneg (pw_nonneg _ _ _) (toll_pos _).le) (fun i => pair_toll hq _)
  rw [← sum_bits t f] at h
  simpa only [f, Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum, layerWeight,
    pw, defects, dist_pairs t, Finset.mul_sum, bits] using h

end PC002100

/- Nonnegative transition sums over four consecutive layers. -/
namespace PC002100
variable {m q : ℕ}

lemma step_toll (hq : 2 ≤ q) (t : ℕ) (s b x : Configuration m) :
    (∑ z, cutStep q t s b x z / decay ^ (3 * dist x z)) ≤ decay ^ defects t x := by
  have aux (f : Configuration m → ℚ) (c : ℚ) : (∑ y, f y) / c = ∑ y, f y / c := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [cutStep, aux]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) (layer_toll hq t x)
  intro y _
  have hh := div_nonneg (layer_nonneg q t x y) (toll_pos (dist x y)).le
  refine le_trans ?_ (mul_le_of_le_one_right hh (clamp_toll hq s b y))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [div_mul_div_comm, ← pow_add, ← Nat.mul_add]
  exact div_le_div_of_nonneg_left (mul_nonneg (layer_nonneg _ _ _ _) (clamp_nonneg _ _ _ _ _))
    (toll_pos _) (toll_mono (Nat.mul_le_mul_left 3 (dist_triangle x y z)))

lemma step_decay (hq : 2 ≤ q) (t k : ℕ) (hk : k ≤ 3) (s b x : Configuration m) :
    (∑ z, cutStep q t s b x z * decay ^ budget (t+1) z k) ≤
      decay ^ budget t x (k+1) := by
  rw [budget, pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (step_toll hq t s b x) (pow_pos decay_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z _
  rw [div_mul_eq_mul_div, le_div_iff₀ (toll_pos _), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (toll_mono ((budget_le (t+1) k x z).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _))) (step_nonneg _ _ _ _ _ _)

lemma walk_decay (hq : 2 ≤ q) (s b : Configuration m) (t k : ℕ) (hk : k ≤ 4)
    (x : Configuration m) :
    (∑ z, walk q s b t k x z) ≤ decay ^ budget t x k := by
  induction k generalizing t x with
  | zero => simp [walk, budget]
  | succ k ih =>
    simp only [walk]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum ?_) (step_decay hq t k (by omega) (reach s (t+1) k) b x)
    intro y _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _ (by omega) _) (step_nonneg _ _ _ _ _ _)

lemma round_mass (hq : 2 ≤ q) {s b : Configuration m} (hb : exterior s b) (t : ℕ) :
    (∑ z, cutMass q (t+4) s b z) ≤
      ∑ x, cutMass q t (reach s t 4) b x * decay ^ budget t x 4 := by
  simp_rw [cone_sum hq hb t 4]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (walk_decay hq s b t 4 le_rfl x) (cut_nonneg _ _ _ _ _)

end PC002100

/- Encode a spin configuration by one bit and the defect bits on scheduled edges.
   This is the connectivity argument used for the cut count in #5918 §7. -/
namespace PC002100
variable {m : ℕ}
abbrev Edge (m : ℕ) := Fin 4 × Gate m
def ends (e : Edge m) : Site m × Site m := matchingEdge e.1.val e.2

lemma match_period (t : ℕ) (i : Gate m) :
    matchingEdge (t+4) i = matchingEdge t i := by
  unfold matchingEdge
  simp [Nat.add_mod]

lemma match_round (t u : ℕ) (i : Gate m) :
    matchingEdge (4*t + u) i = matchingEdge u i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 4*t.succ + u = 4*t + u + 4 by omega, match_period, ih]

lemma cover_h (a b : Fin (2*m)) (ha : a.val+1 < 2*m) :
    ∃ e : Edge m, ends e = ((a,b),(⟨a.val+1,ha⟩,b)) := by
  let r := a.val % 2
  refine ⟨(⟨r,by unfold r; omega⟩,⟨a.val/2,by omega⟩,b),?_⟩
  have hr : r < 2 := by unfold r; omega
  have he : 2 * (a.val / 2) + r = a.val := by unfold r; omega
  simp only [ends, matchingEdge, Nat.mod_eq_of_lt (show r < 4 by omega), hr, ↓reduceIte,
    Nat.mod_eq_of_lt hr, he, Nat.mod_eq_of_lt ha]

lemma cover_v (a b : Fin (2*m)) (ha : a.val+1 < 2*m) :
    ∃ e : Edge m, ends e = ((b,a),(b,⟨a.val+1,ha⟩)) := by
  let r := 2 + a.val % 2
  refine ⟨(⟨r,by unfold r; omega⟩,⟨a.val/2,by omega⟩,b),?_⟩
  have hr : ¬r < 2 := by unfold r; omega
  have he : 2 * (a.val / 2) + r % 2 = a.val := by unfold r; omega
  simp only [ends, matchingEdge, Nat.mod_eq_of_lt (show r < 4 by unfold r; omega),
    hr, ↓reduceIte, he, Nat.mod_eq_of_lt ha]

lemma propagate_line {n : ℕ} (P : Fin n → Prop) (hn : 0 < n) (hp : P ⟨0,hn⟩)
    (hs : ∀ i : Fin n, ∀ h : i.val+1 < n, P i → P ⟨i.val+1,h⟩) : ∀ i, P i := by
  rintro ⟨i,hi⟩
  induction i with
  | zero => exact hp
  | succ i ih => exact hs ⟨i,by omega⟩ hi (ih (by omega))

lemma propagate (P : Site m → Prop) (hm : 0 < 2*m)
    (hp : P (⟨0,hm⟩,⟨0,hm⟩)) (he : ∀ e, P (ends e).1 → P (ends e).2) :
    ∀ v, P v := by
  rintro ⟨a,b⟩
  apply propagate_line (fun i => P (i,b)) hm _ _ a
  · apply propagate_line (fun j => P (⟨0,hm⟩,j)) hm hp _ b
    intro j hj
    obtain ⟨e,h⟩ := cover_v j ⟨0,hm⟩ hj
    simpa only [h] using he e
  · intro i hi
    obtain ⟨e,h⟩ := cover_h i b hi
    simpa only [h] using he e

def wall (x : Configuration m) (e : Edge m) : Bool :=
  decide (x (ends e).1 ≠ x (ends e).2)

def code (hm : 0 < 2*m) (x : Configuration m) : Bool × (Edge m → Bool) :=
  (x (⟨0,hm⟩,⟨0,hm⟩), wall x)

lemma code_inj (hm : 0 < 2*m) : Function.Injective (code hm) := by
  intro x y h
  have h0 := congrArg Prod.fst h
  have hw : wall x = wall y := congrArg Prod.snd h
  funext v
  refine propagate (fun i => x i = y i) hm h0 ?_ v
  intro e hv
  have he := congrFun hw e
  simp only [wall, hv] at he
  revert he
  cases y (ends e).1 <;> cases x (ends e).2 <;> cases y (ends e).2 <;> decide

lemma budget_period (t u : ℕ) (x : Configuration m) :
    defects (4*t + u) x = defects u x := by simp [defects, bits, match_round]

lemma round_budget (t : ℕ) (x : Configuration m) :
    budget (4*t) x 4 = ∑ e : Edge m, if wall x e then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  have h (u : Fin 4) : (∑ i, if wall x (u,i) then 1 else 0 : ℕ) = defects u.val x := by
    apply Finset.sum_congr rfl
    intro i _
    have hd (a b : Bool) : (if decide (a ≠ b) then (1:ℕ) else 0) = diff a b := by
      cases a <;> cases b <;> decide
    exact hd _ _
  simp_rw [h]
  rw [show 4*t = 4*t + 0 by simp]
  simp only [budget, ← Nat.add_assoc, budget_period, Nat.add_zero]
  simp [Fin.sum_univ_succ, add_assoc, budget_period]
  simpa using budget_period t 0 x

end PC002100

/- First consequence of the four-layer bound. -/
namespace PC002100
variable {m q : ℕ}

lemma varying_wall (hm : 0 < 2*m) (x : Configuration m) (h : varying x) :
    ∃ e, wall x e = true := by
  by_contra! hn
  let c := x (⟨0,hm⟩,⟨0,hm⟩)
  have hx : x = fun _ => c := by
    apply code_inj hm
    refine Prod.ext ?_ ?_
    · rfl
    funext e
    change wall x e = wall (fun _ => c) e
    rw [Bool.eq_false_iff.mpr (hn e)]
    simp [wall]
  cases hc : c
  · exact h.1 (hx.trans (by rw [hc]))
  · exact h.2 (hx.trans (by rw [hc]))

lemma budget_pos (hm : 0 < 2*m) (x : Configuration m) (h : varying x) (t : ℕ) :
    1 ≤ budget (4*t) x 4 := by
  rw [round_budget]
  obtain ⟨e,he⟩ := varying_wall hm x h
  have hh := Finset.single_le_sum (s := Finset.univ) (a := e)
    (f := fun f => if wall x f then (1:ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  simpa only [he, ↓reduceIte] using hh

def full (m : ℕ) : Configuration m := fun _ => true

lemma clamp_all (q : ℕ) (b x z : Configuration m) :
    clamp q (full m) b x z = if z = x then 1 else 0 := by
  split
  · rename_i h
    subst z
    simp [clamp, pin, full]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pin, full, hi])

lemma full_step (q t : ℕ) (b x z : Configuration m) :
    cutStep q t (full m) b x z = layerWeight q t x z := by
  simp [cutStep, clamp_all]

lemma layer_fixed (q t : ℕ) (b : Bool) (y : Configuration m) (hy : y ≠ fun _ => b) :
    layerWeight q t (fun _ => b) y = 0 := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hy
  obtain ⟨⟨i,c⟩,rfl⟩ := (port_bijective t).surjective v
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [pairWeight, ↓reduceIte]
  cases c <;> simp [port] at hv <;> simp [hv]

open Classical in
lemma survival_step (hq : 2 ≤ q) (m t k : ℕ) (hk : k ≤ 3) :
    (∑ y : Configuration m, coeff q m (t+1) y *
      (if varying y then decay ^ budget (t+1) y k else 0)) ≤
    ∑ x, coeff q m t x * (if varying x then decay ^ budget t x (k+1) else 0) := by
  rw [transfer]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (coeff_nonneg _ _ _)
  split
  · have ht := step_decay hq t k hk (full m) (full m) x
    simp only [full_step] at ht
    refine le_trans (Finset.sum_le_sum ?_) ht
    intro y _
    apply mul_le_mul_of_nonneg_left _ (layer_nonneg _ _ _ _)
    split
    · exact le_rfl
    · exact (pow_pos decay_pos _).le
  · rename_i h
    unfold varying at h
    rw [not_and_or, not_not, not_not] at h
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro y _
    split
    · rename_i hy
      rcases h with rfl | rfl
      · rw [layer_fixed _ _ _ _ hy.1, zero_mul]
      · rw [layer_fixed _ _ _ _ hy.2, zero_mul]
    · rw [mul_zero]

open Classical in
lemma survival_round (hq : 2 ≤ q) (m t : ℕ) :
    surviving q m (t+4) ≤ ∑ x, coeff q m t x *
      (if varying x then decay ^ budget t x 4 else 0) := by
  have h := (((survival_step hq m (t+3) 0 (by decide)).trans
    (survival_step hq m (t+2) 1 (by decide))).trans (survival_step hq m (t+1) 2 (by decide))).trans
      (survival_step hq m t 3 (by decide))
  simpa only [surviving, budget, pow_zero, mul_ite, mul_one, mul_zero] using h

lemma cycle_loss (hq : 2 ≤ q) (hm : 0 < 2*m) (t : ℕ) :
    surviving q m (4*(t+1)) ≤ decay * surviving q m (4*t) := by
  classical
  rw [Nat.mul_add, Nat.mul_one]
  refine (survival_round hq m _).trans ?_
  rw [surviving, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split
  · rename_i hx
    rw [mul_comm decay]
    exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using toll_mono (budget_pos hm x hx t))
      (coeff_nonneg _ _ _)
  · simp

end PC002100

namespace PC002100
variable {q m : ℕ}

lemma survival_limit (hq : 2 ≤ q) (m d : ℕ) : surviving q m d ≤ (2:ℚ) ^ siteCount m := by
  classical
  have h : (∑ _x : Configuration m, (1:ℚ)) = 2 ^ siteCount m := by
    simp [Configuration, siteCount, pow_two]
  rw [← h, surviving]
  apply Finset.sum_le_sum
  intro x _
  split
  · exact coeff_bound hq _ _
  · norm_num

lemma decay14 : decay ^ 14 ≤ 1/2 := by norm_num [decay]

lemma survival_linear (hq : 2 ≤ q) (hm : 2 ≤ m) (t u : ℕ) :
    surviving q m (4*(u+t)) ≤ decay ^ t * surviving q m (4*u) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact le_trans (cycle_loss hq (by omega) _) (mul_le_mul_of_nonneg_left ih decay_pos.le)

lemma survival_nonneg (q m d : ℕ) : 0 ≤ surviving q m d := by
  unfold surviving
  apply Finset.sum_nonneg
  intro x _
  split
  · exact coeff_nonneg _ _ _
  · exact le_rfl

lemma survival_halvings (hq : 2 ≤ q) (hm : 2 ≤ m) (u s : ℕ)
    (h : surviving q m (4*u) ≤ 2 ^ s) : surviving q m (4*(u+14*s)) ≤ 1 := by
  refine (survival_linear hq hm _ _).trans ?_
  rw [pow_mul]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (pow_pos decay_pos 14).le decay14 s)
    h (survival_nonneg _ _ _) (by positivity)) ?_
  rw [← mul_pow]
  norm_num

theorem linear_depth (hq : 2 ≤ q) (hm : 2 ≤ m) (D : ℕ) (hd : 56 * siteCount m ≤ D) :
    brickworkCollision q m D ≤ 2 * haarCollision q (siteCount m) := by
  have hn : 0 < siteCount m := by unfold siteCount; positivity
  apply collision_of_surviving hq (d := 4*(0+14*siteCount m)) (by omega) (by omega)
  exact (survival_halvings hq hm 0 _ (survival_limit hq m 0)).trans (by norm_num)

end PC002100

namespace PC002100
variable {q m : ℕ}

lemma code_sum {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ)
    (hi : Function.Injective f) (g : κ → ℚ) (hg : ∀ a, 0 ≤ g a) :
    (∑ i, g (f i)) ≤ ∑ a, g a := by
  classical
  rw [← Finset.sum_image hi.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg hg

lemma card_edges (m : ℕ) : Fintype.card (Edge m) = 2 * siteCount m := by
  simp [Edge, Gate, siteCount]
  ring

lemma binary_sum {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℚ) :
    (∑ a : Bool × (ι → Bool), p ^ (∑ i, if a.2 i then 1 else 0 : ℕ)) =
      2 * (1+p) ^ Fintype.card ι := by
  classical
  let f := fun (_ : ι) (b : Bool) => p ^ (if b then (1:ℕ) else 0)
  have hh : (∑ y : ι → Bool, p ^ (∑ i, if y i then 1 else 0 : ℕ)) = (1+p)^Fintype.card ι := by
    simp only [← Finset.prod_pow_eq_pow_sum]
    rw [← Fintype.prod_sum f]
    simp [f, add_comm]
  rw [Fintype.sum_prod_type]
  simp only [hh, Fintype.sum_bool]
  ring

lemma defect_sum (hm : 0 < 2*m) (t : ℕ) (p : ℚ) (hp : 0 ≤ p) :
    (∑ x : Configuration m, p ^ budget (4*t) x 4) ≤ 2 * (1+p) ^ (2*siteCount m) := by
  rw [← card_edges m, ← binary_sum]
  simp_rw [round_budget]
  exact code_sum (code hm) (code_inj hm) (fun a => p ^ (∑ i, if a.2 i then 1 else 0 : ℕ))
    (fun _ => pow_nonneg hp _)

lemma small_power (p : ℚ) (hp : 0 ≤ p) (n : ℕ) (hn : n*p ≤ (1:ℚ)/2) :
    (1+p)^n ≤ 2 := by
  have hu (k : ℕ) : (1+p)^k * (1 - k*p) ≤ 1 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (1+p)^k)) ih
      nlinarith [mul_nonneg (by positivity : 0 ≤ (k:ℚ)+1) (sq_nonneg p)]
  have h := mul_le_mul_of_nonneg_left (show (1:ℚ)/2 ≤ 1-n*p by linarith)
    (by positivity : 0 ≤ (1+p)^n)
  linarith [hu n]

lemma defect_moment (hm : 2 ≤ m) (t s : ℕ) (hs : 4*siteCount m ≤ 2^s) :
    (∑ x : Configuration m, (((1:ℚ)/2)^s) ^ (budget (4*t) x 4)) ≤ 4 := by
  refine (defect_sum (by omega : 0 < 2*m) t (((1:ℚ)/2)^s) (by positivity)).trans ?_
  have h : (↑(2*siteCount m) : ℚ) * (1/2)^s ≤ 1/2 := by
    rw [div_pow, one_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hh : (4:ℚ)*siteCount m ≤ 2^s := by exact_mod_cast hs
    push_cast
    linarith
  linarith [small_power (((1:ℚ)/2)^s) (by positivity) (2*siteCount m) h]
end PC002100

/- Discrete dyadic threshold iteration. A global application costs O(log² n).
   The same iteration can be applied to smaller regions using a local moment bound. -/
namespace PC002100
variable {m q : ℕ}

def width (s : ℕ) := 28*s + 3

lemma two_mono {i j : ℕ} (h : i ≤ j) : (2:ℚ)^i ≤ 2^j :=
  pow_le_pow_right₀ (by norm_num) h

lemma split_weight (s j M : ℕ) {w : ℚ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    w * decay^M ≤ w / 2^(2*j) + (((1:ℚ)/2)^s)^M * 2^(28*s*j) := by
  by_cases h : 28*j ≤ M
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hd : decay^M ≤ 1 / (2:ℚ)^(2*j) := by
      apply le_trans (toll_mono (show 14*(2*j) ≤ M by omega))
      rw [pow_mul]
      simpa only [div_pow, one_pow] using pow_le_pow_left₀ (pow_pos decay_pos _).le decay14 (2*j)
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hd h0
  · apply le_add_of_nonneg_of_le (by positivity)
    have htop := mul_le_of_le_one_right h0
      (show decay ^ M ≤ 1 from pow_le_one₀ decay_pos.le decay_le)
    refine (htop.trans h1).trans ?_
    rw [← pow_mul, div_pow, one_pow, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity), one_mul]
    apply two_mono
    have ha := Nat.mul_le_mul_left s (show M ≤ 28*j by omega)
    simpa only [mul_left_comm, mul_comm, mul_assoc] using ha

lemma mass_step {ι : Type} [Fintype ι] (w : ι → ℚ) (M : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ 1) (s j : ℕ)
    (hmom : (∑ i, (((1:ℚ)/2)^s)^(M i)) ≤ 4^j) :
    (∑ i, w i * decay ^ M i) ≤ (∑ i, w i) / 2^(2*j) + 2^((28*s+2)*j) := by
  refine le_trans (Finset.sum_le_sum (fun i _ => split_weight s j (M i) (hw i) (hu i))) ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  conv_lhs => lhs; simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply add_le_add le_rfl
  rw [Nat.add_mul, pow_add, pow_mul (2:ℚ) 2, mul_comm ((2:ℚ)^(28*s*j))]
  rw [show (2:ℚ)^2=4 by norm_num]
  exact mul_le_mul_of_nonneg_right hmom (by positivity : (0:ℚ) ≤ 2^(28*s*j))

lemma global_step (hq : 2 ≤ q) (hm : 2 ≤ m) {s : ℕ} (hs : 4*siteCount m ≤ 2^s)
    (t j : ℕ) (hj : 1 ≤ j) : surviving q m (4*(t+1)) ≤
      surviving q m (4*t) / 2^(2*j) + 2^((28*s+2)*j) := by
  classical
  let w (x : Configuration m) := if varying x then coeff q m (4*t) x else 0
  have hw (x) : 0 ≤ w x := by unfold w; split; exact coeff_nonneg _ _ _; exact le_rfl
  have hu (x) : w x ≤ 1 := by unfold w; split; exact coeff_bound hq _ _; norm_num
  have h4 : (4:ℚ) ≤ 4^j := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 4) hj
  rw [Nat.mul_add, Nat.mul_one]
  refine (survival_round hq m _).trans ?_
  have h := mass_step w (fun x => budget (4*t) x 4) hw hu s j
    ((defect_moment hm t s hs).trans h4)
  simpa only [w, surviving, ite_mul, mul_ite, mul_zero, zero_mul] using h

end PC002100

namespace PC002100
variable {s k : ℕ}

def StageRule (u : ℕ → ℚ) (s k : ℕ) : Prop :=
  ∀ t j, k ≤ j → u (t+1) ≤ u t / 2^(2*j) + 2^((28*s+2)*j)

lemma reduce_stage {u : ℕ → ℚ} (r : StageRule u s k) (hk : 1 ≤ k)
    (t j : ℕ) (hj : k ≤ j) (l : ℕ)
    (hu : u t ≤ 2^(width s*j + j*l)) : u (t+l) ≤ 2^(width s*j) := by
  induction l generalizing t with
  | zero => simpa using hu
  | succ l ih =>
    rw [show t+l.succ = t+1+l by omega]
    apply ih
    let B := width s*j+j*l
    have hjp : 1 ≤ j := hk.trans hj
    have h1 : 2 * (u t / 2^(2*j)) ≤ (2:ℚ)^B := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← pow_add]
      refine le_trans (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℚ) ≤ 2)) ?_
      rw [← pow_succ']
      apply two_mono
      unfold B
      rw [Nat.mul_succ]
      omega
    have h2 : 2 * 2^((28*s+2)*j) ≤ (2:ℚ)^B := by
      rw [← pow_succ']
      apply two_mono
      unfold B width
      rw [Nat.add_mul, Nat.add_mul]
      omega
    have h3 := r t j hj
    change u (t+1) ≤ (2:ℚ)^B
    linarith only [h1,h2,h3]

lemma dyadic {u : ℕ → ℚ} (r : StageRule u s k) (hk : 1 ≤ k)
    (t a : ℕ) (h : u t ≤ 2^(width s*(k*2^a))) :
    u (t + width s*a) ≤ 2^(width s*k) := by
  induction a generalizing t with
  | zero => simpa using h
  | succ a ih =>
    rw [show t + width s*a.succ = t + width s + width s*a by rw [Nat.mul_succ]; omega]
    apply ih
    have hj : k ≤ k*2^a := Nat.le_mul_of_pos_right k (by positivity)
    apply reduce_stage r hk t _ hj (width s)
    convert h using 2
    ring
end PC002100

namespace PC002100
variable {m q s : ℕ}

lemma global_dyadic (hq : 2 ≤ q) (hm : 2 ≤ m) (hs : 4*siteCount m ≤ 2^s) :
    surviving q m (4*(width s*s)) ≤ 2^width s := by
  let u := fun t => surviving q m (4*t)
  have r : StageRule u s 1 := global_step hq hm hs
  have h : u 0 ≤ 2^(width s * (1 * 2^s)) := by
    refine le_trans (survival_limit hq m _) (two_mono ?_)
    rw [one_mul]
    exact le_trans (by omega : siteCount m ≤ 2^s) (Nat.le_mul_of_pos_left _ (by unfold width; omega))
  simpa only [u, Nat.zero_add, mul_one] using dyadic r le_rfl 0 s h

/-- Explicit depth of order log² n when s is the smallest integer with 4n ≤ 2^s. -/
theorem log_squared_depth (hq : 2 ≤ q) (hm : 2 ≤ m) (hs : 4*siteCount m ≤ 2^s)
    (D : ℕ) (hd : 4*(28*s+3)*(s+14) ≤ D) :
    brickworkCollision q m D ≤ 2 * haarCollision q (siteCount m) := by
  have hw : 0 < width s := by unfold width; omega
  have h := survival_halvings hq hm _ _ (global_dyadic hq hm hs)
  apply collision_of_surviving hq (d := 4*(width s*s+14*width s)) (by omega)
  · convert hd using 1
    unfold width
    ring
  · exact h.trans (by norm_num)

end PC002100

/- Joint count over configurations and exterior assignments.
   The anchor and defect-support hypotheses below are the geometric interface of #5918 §§3,7. -/
namespace PC002100
variable {m s k L : ℕ} {ι : Type} [Fintype ι]

def supported (E : Finset (Edge m)) (x : Configuration m) : Prop :=
  ∀ e, e ∉ E → wall x e = false

def localCode (hm : 0 < 2*m) (E : Finset (Edge m)) (x : Configuration m) :
    Bool × (↥E → Bool) := ((code hm x).1, fun e => wall x e.val)

omit [Fintype ι] in
lemma local_inj (hm : 0 < 2*m) (E : Finset (Edge m))
    (x : ι → Configuration m) (hi : Function.Injective x)
    (hs : ∀ i, supported E (x i)) : Function.Injective (fun i => localCode hm E (x i)) := by
  intro i j h
  apply hi
  apply code_inj hm
  have h0 := congrArg Prod.fst h
  refine Prod.ext h0 ?_
  funext e
  change wall (x i) e = wall (x j) e
  by_cases he : e ∈ E
  · exact congrFun (congrArg Prod.snd h) ⟨e,he⟩
  · rw [hs i e he, hs j e he]

lemma local_budget (t : ℕ) (E : Finset (Edge m)) (x : Configuration m)
    (h : supported E x) :
    budget (4*t) x 4 = ∑ e : ↥E, if wall x e.val then 1 else 0 := by
  rw [round_budget]
  have hh := Finset.sum_subset (Finset.subset_univ E)
    (f := fun e => if wall x e then (1:ℕ) else 0)
    (by intro e _ he; simp [h e he])
  rw [← hh]
  exact (Finset.sum_attach E (fun e => if wall x e then (1:ℕ) else 0)).symm

lemma local_defect_sum (hm : 0 < 2*m) (E : Finset (Edge m)) (x : ι → Configuration m)
    (hi : Function.Injective x) (hs : ∀ i, supported E (x i)) (t : ℕ) (p : ℚ) (hp : 0 ≤ p) :
    (∑ i, p ^ budget (4*t) (x i) 4) ≤ 2 * (1+p)^E.card := by
  classical
  rw [← Fintype.card_coe, ← binary_sum]
  simp_rw [fun i => local_budget t E (x i) (hs i)]
  exact code_sum _ (local_inj hm E x hi hs)
    (fun a => p ^ (∑ e, if a.2 e then 1 else 0 : ℕ)) (fun _ => pow_nonneg hp _)

lemma local_moment (hm : 0 < 2*m) (E : Finset (Edge m)) (x : ι → Configuration m)
    (hi : Function.Injective x) (hs : ∀ i, supported E (x i))
    (hk : 1 ≤ k) (hl : E.card ≤ L*k) (hp : 2*L ≤ 2^s) (t : ℕ) :
    (∑ i, (((1:ℚ)/2)^s) ^ budget (4*t) (x i) 4) ≤ 4^k := by
  refine (local_defect_sum hm E x hi hs t (((1:ℚ)/2)^s) (by positivity)).trans ?_
  have h : (L:ℚ)*(1/2)^s ≤ 1/2 := by
    rw [div_pow, one_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hh : (2:ℚ)*L ≤ 2^s := by exact_mod_cast hp
    linarith
  have hh := small_power (((1:ℚ)/2)^s) (by positivity) L h
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show 1 ≤ 1+((1:ℚ)/2)^s by exact le_add_of_nonneg_right (by positivity)) hl) (by norm_num)) ?_
  rw [pow_mul, show (4:ℚ) = 2*2 by norm_num, mul_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hh k) (by positivity) (by positivity)
  simpa only [pow_one] using two_mono hk

end PC002100

namespace PC002100
variable {m s k L : ℕ} {ι : Type} [Fintype ι]

lemma local_start (hm : 0 < 2*m) (E : Finset (Edge m)) (x : ι → Configuration m)
    (hi : Function.Injective x) (hs : ∀ i, supported E (x i))
    (hk : 1 ≤ k) (hl : E.card ≤ L*k) (hp : 2*L ≤ 2^s)
    (w : ι → ℚ) (hu : ∀ i, w i ≤ 1) :
    (∑ i, w i) ≤ 2^(width s*(k*2^s)) := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)).trans ?_
  have h := local_defect_sum hm E x hi hs 0 1 (by norm_num)
  simp only [one_pow, one_add_one_eq_two, ← pow_succ'] at h
  refine h.trans (two_mono ?_)
  have hL : L+1 ≤ 2^s := by
    have hp' : 0 < (2:ℕ)^s := by positivity
    omega
  calc
    _ ≤ (L+1)*k := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ 2^s*k := Nat.mul_le_mul_right k hL
    _ ≤ width s*(k*2^s) := by
      rw [Nat.mul_comm (2^s)]
      exact Nat.le_mul_of_pos_left _ (by unfold width; omega)

lemma local_iter (hm : 0 < 2*m) (E : Finset (Edge m)) (x : ι → Configuration m)
    (hi : Function.Injective x) (hs : ∀ i, supported E (x i))
    (hk : 1 ≤ k) (hl : E.card ≤ L*k) (hp : 2*L ≤ 2^s)
    (t : ℕ) (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ 1)
    (j : ℕ) (hj : k ≤ j) :
    (∑ i, w i * decay ^ budget (4*t) (x i) 4) ≤
      (∑ i, w i) / 2^(2*j) + 2^((28*s+2)*j) :=
  mass_step w _ hw hu s j ((local_moment hm E x hi hs hk hl hp t).trans
    (pow_le_pow_right₀ (by norm_num) hj))

end PC002100

/- Filling and anchors (Damböck #5918 §§3,7) described by determination of spins.
   No connected-component enumeration is needed. A is the set of permanent anchors. -/
namespace PC002100
variable {m q : ℕ}

def sameOn (A : Site m → Prop) (x y : Configuration m) : Prop :=
  ∀ v, A v → x v = y v

open Classical in
noncomputable def fill (r : Configuration m) (A : Site m → Prop) : Configuration m :=
  fun v => decide (r v = true ∨ ∃ x y, exterior r x ∧ exterior r y ∧ sameOn A x y ∧ x v ≠ y v)

lemma fill_off {r : Configuration m} {A : Site m → Prop} {v : Site m}
    (h : fill r A v = false) :
    r v = false ∧ ∀ x y, exterior r x → exterior r y → sameOn A x y → x v = y v := by
  classical
  simp only [fill, decide_eq_false_iff_not] at h
  refine ⟨Bool.eq_false_iff.mpr (fun hv => h (Or.inl hv)), ?_⟩
  intro x y hx hy ha
  exact Classical.byContradiction fun hn => h (Or.inr ⟨x,y,hx,hy,ha,hn⟩)

lemma anchor_off {r : Configuration m} {A : Site m → Prop}
    (hr : ∀ v, A v → r v = false) (v : Site m) (hv : A v) : fill r A v = false := by
  classical
  simp only [fill, decide_eq_false_iff_not]
  rintro (h | ⟨x,y,hx,hy,he,hne⟩)
  · simp [hr v hv] at h
  · exact hne (he v hv)

def prescribed (s x : Configuration m) : Configuration m :=
  fun v => if s v then false else x v

open Classical in
noncomputable def labels (r : Configuration m) (A : Site m → Prop) : Finset (Configuration m) :=
  (Finset.univ.filter (exterior r)).image (prescribed (fill r A))

lemma in_labels {r b : Configuration m} {A : Site m → Prop} :
    b ∈ labels r A ↔ ∃ x, exterior r x ∧ prescribed (fill r A) x = b := by
  classical
  simp [labels]

lemma label_exterior {r b : Configuration m} {A : Site m → Prop}
    (hb : b ∈ labels r A) : exterior (fill r A) b := by
  obtain ⟨x,hx,rfl⟩ := in_labels.mp hb
  intro t i hu hv
  simp only [prescribed, hu, hv, Bool.false_eq_true, ↓reduceIte]
  exact hx t i (fill_off hu).1 (fill_off hv).1

lemma label_unique {r b c : Configuration m} {A : Site m → Prop}
    (hr : ∀ v, A v → r v = false)
    (hb : b ∈ labels r A) (hc : c ∈ labels r A) (h : sameOn A b c) : b = c := by
  obtain ⟨x,hx,rfl⟩ := in_labels.mp hb
  obtain ⟨y,hy,rfl⟩ := in_labels.mp hc
  have ha : sameOn A x y := by
    intro v hv
    simpa [prescribed, anchor_off hr v hv] using h v hv
  funext v
  cases he : fill r A v with
  | false => simp [prescribed, he, (fill_off he).2 x y hx hy ha]
  | true => simp [prescribed, he]

lemma cut_support (q t : ℕ) (s b z : Configuration m) (h : cutMass q t s b z ≠ 0) :
    agrees s b z := by
  intro v hv
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro x _
  have h0 : clamp q s b x z = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ v) (by simp [pin, hv, hn])
  rw [h0, mul_zero]

lemma anchor_unique {r s b c z : Configuration m} {A : Site m → Prop}
    (hr : ∀ v, A v → r v = false) (hs : ∀ v, A v → s v = false)
    (hb : b ∈ labels r A) (hc : c ∈ labels r A)
    (hz : agrees s b z) (hw : agrees s c z) : b = c := by
  apply label_unique hr hb hc
  intro v hv
  exact (hz v (hs v hv)).symm.trans (hw v (hs v hv))

lemma perimeter {r s b z : Configuration m} {A : Site m → Prop}
    (hb : b ∈ labels r A) (h : ∀ v, fill r A v = true → s v = true)
    (hz : agrees s b z) (E : Finset (Edge m))
    (he : ∀ e, e ∉ E → s (ends e).1 = false ∧ s (ends e).2 = false) : supported E z := by
  intro e hn
  obtain ⟨hu,hv⟩ := he e hn
  have ho (v) (hf : s v = false) : fill r A v = false :=
    Bool.eq_false_iff.mpr fun hh => Bool.noConfusion ((h v hh).symm.trans hf)
  have hh : b (ends e).1 = b (ends e).2 :=
    label_exterior hb e.1.val e.2 (ho _ hu) (ho _ hv)
  simp [wall, hz _ hu, hz _ hv, hh]

end PC002100

/- Pooling the restricted coefficients at a fixed cut over all exterior assignments. -/
namespace PC002100
variable {m q : ℕ}

noncomputable def jointMass (q d : ℕ) (r : Configuration m) (A : Site m → Prop)
    (s : Configuration m) (f : Configuration m → ℚ) : ℚ :=
  ∑ b ∈ labels r A, ∑ z, cutMass q d s b z * f z

abbrev Joint (r : Configuration m) (A : Site m → Prop) :=
  ↥(labels r A) × Configuration m

def jointEntry (q d : ℕ) (r : Configuration m) (A : Site m → Prop)
    (s : Configuration m) (i : Joint r A) : ℚ := cutMass q d s i.1.val i.2

noncomputable def liveSet (q d : ℕ) (r : Configuration m) (A : Site m → Prop)
    (s : Configuration m) : Finset (Joint r A) :=
  Finset.univ.filter fun i => jointEntry q d r A s i ≠ 0

lemma joint_sum (q d : ℕ) (r : Configuration m) (A : Site m → Prop)
    (s : Configuration m) (f : Configuration m → ℚ) :
    jointMass q d r A s f =
    ∑ i : ↥(liveSet q d r A s), jointEntry q d r A s i.val * f i.val.2 := by
  classical
  let g (i : Joint r A) := jointEntry q d r A s i * f i.2
  have h : (∑ i ∈ liveSet q d r A s, g i) = ∑ i, g i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [liveSet] at hi
    simp [g, hi]
  change jointMass q d r A s f = ∑ i : ↥(liveSet q d r A s), g i.val
  rw [show (∑ i : ↥(liveSet q d r A s), g i.val) = ∑ i ∈ liveSet q d r A s, g i from
    Finset.sum_attach _ _, h, Fintype.sum_prod_type]
  exact (Finset.sum_attach (labels r A) (fun b => ∑ z, cutMass q d s b z * f z)).symm

lemma live_agrees {d : ℕ} {r s : Configuration m} {A : Site m → Prop}
    (i : ↥(liveSet q d r A s)) : agrees s i.val.1.val i.val.2 :=
  cut_support q d _ _ _ (Finset.mem_filter.mp i.property).2

lemma live_inj (q d : ℕ) {r s : Configuration m} {A : Site m → Prop}
    (hr : ∀ v, A v → r v = false) (hs : ∀ v, A v → s v = false) :
    Function.Injective (fun i : ↥(liveSet q d r A s) => i.val.2) := by
  intro i j h
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) h
  change i.val.2 = j.val.2 at h
  have hj := live_agrees j
  rw [← h] at hj
  exact anchor_unique hr hs i.val.1.property j.val.1.property (live_agrees i) hj

end PC002100

namespace PC002100
variable {m q k s L : ℕ}

structure LocalCut (r : Configuration m) (A : Site m → Prop) (S : Configuration m)
    (E : Finset (Edge m)) : Prop where
  core : ∀ v, A v → r v = false
  inactive : ∀ v, A v → S v = false
  contains : ∀ v, fill r A v = true → S v = true
  boundary : ∀ e, e ∉ E → S (ends e).1 = false ∧ S (ends e).2 = false

lemma joint_start (hq : 2 ≤ q) (hm : 0 < 2*m) {r S : Configuration m} {A : Site m → Prop}
    {E : Finset (Edge m)} (hc : LocalCut r A S E)
    (hk : 1 ≤ k) (hl : E.card ≤ L*k) (hp : 2*L ≤ 2^s) :
    jointMass q 0 r A S (fun _ => 1) ≤ 2^(width s*(k*2^s)) := by
  rw [joint_sum]
  simp only [mul_one]
  apply local_start hm E _ (live_inj q 0 hc.core hc.inactive) _ hk hl hp
  · exact fun i => cut_bound hq _ _ _ _
  · intro i
    exact perimeter i.val.1.property hc.contains (live_agrees i) E hc.boundary

lemma joint_step (hq : 2 ≤ q) (hm : 0 < 2*m) {r S : Configuration m}
    {A : Site m → Prop} {E : Finset (Edge m)} (t : ℕ)
    (hc : LocalCut r A (reach S (4*t) 4) E)
    (hh : ∀ v, fill r A v = true → S v = true)
    (hk : 1 ≤ k) (hl : E.card ≤ L*k) (hp : 2*L ≤ 2^s)
    (j : ℕ) (hj : k ≤ j) :
    jointMass q (4*(t+1)) r A S (fun _ => 1) ≤
      jointMass q (4*t) r A (reach S (4*t) 4) (fun _ => 1) / 2^(2*j) + 2^((28*s+2)*j) := by
  have h : jointMass q (4*(t+1)) r A S (fun _ => 1) ≤
      jointMass q (4*t) r A (reach S (4*t) 4) (fun x => decay ^ budget (4*t) x 4) := by
    simp only [jointMass, mul_one, Nat.mul_add]
    apply Finset.sum_le_sum
    intro b hb
    apply round_mass hq
    intro u i ha hb'
    apply label_exterior hb
    · exact Bool.eq_false_iff.mpr fun h0 => Bool.noConfusion ((hh _ h0).symm.trans ha)
    · exact Bool.eq_false_iff.mpr fun h0 => Bool.noConfusion ((hh _ h0).symm.trans hb')
  refine h.trans ?_
  rw [joint_sum, joint_sum]
  simp only [mul_one]
  exact local_iter hm E _ (live_inj q (4*t) hc.core hc.inactive)
    (fun i => perimeter i.val.1.property hc.contains (live_agrees i) E hc.boundary)
    hk hl hp t _ (fun _ => cut_nonneg _ _ _ _ _) (fun _ => cut_bound hq _ _ _ _) j hj

end PC002100

/- A finite-horizon form of the iteration. -/
namespace PC002100
variable {m q s L k : ℕ}

lemma reach_append (S : Configuration m) (t i j : ℕ) :
    reach S t (i+j) = reach (reach S (t+i) j) t i := by
  induction i generalizing t with
  | zero => simp [reach]
  | succ i ih =>
    rw [Nat.succ_add, reach, ih, reach, show t+1+i = t+i.succ by omega]

lemma dyadic_until (u : ℕ → ℚ) (hk : 1 ≤ k)
    (hu : ∀ i, 0 ≤ u i) (h0 : u 0 ≤ 2^(width s*(k*2^s)))
    (hs : ∀ t < width s*s, ∀ j, k ≤ j →
      u (t+1) ≤ u t / 2^(2*j) + 2^((28*s+2)*j)) :
    u (width s*s) ≤ 2^(width s*k) := by
  let v := fun i => if i ≤ width s*s then u i else 0
  have hv (i) : 0 ≤ v i := by unfold v; split; exact hu _; exact le_rfl
  have hr : StageRule v s k := by
    intro t j hj
    by_cases h : t < width s*s
    · simpa [v, h.le, Nat.succ_le_of_lt h] using hs t h j hj
    · rw [show v (t+1) = 0 by simp [v, show ¬t+1 ≤ width s*s by omega]]
      exact add_nonneg (div_nonneg (hv _) (by positivity)) (by positivity)
  have h := dyadic hr hk 0 s (by simpa [v] using h0)
  simpa [v] using h

noncomputable def mask (S : Configuration m) (T t : ℕ) :=
  reach S (4*t) (4*(T-t))

lemma mask_step (S : Configuration m) {T t : ℕ} (ht : t < T) :
    mask S T t = reach (mask S T (t+1)) (4*t) 4 := by
  unfold mask
  rw [show 4*(T-t) = 4 + 4*(T-(t+1)) by omega, reach_append, show 4*t+4 = 4*(t+1) by omega]

noncomputable def pooled (q : ℕ) (r : Configuration m) (A : Site m → Prop) (T t : ℕ) : ℚ :=
  jointMass q (4*t) r A (mask (fill r A) T t) (fun _ => 1)

lemma pooled_bound (hq : 2 ≤ q) (hm : 0 < 2*m) (r : Configuration m) (A : Site m → Prop)
    (T : ℕ) (E : Finset (Edge m)) (hk : 1 ≤ k) (hl : E.card ≤ L*k) (hp : 2*L ≤ 2^s)
    (ht : width s*s ≤ T)
    (hc : ∀ t ≤ T, LocalCut r A (mask (fill r A) T t) E) :
    pooled q r A T (width s*s) ≤ 2^(width s*k) := by
  apply dyadic_until (pooled q r A T) hk
  · intro i
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (cut_nonneg _ _ _ _ _) (by norm_num)
  · exact joint_start hq hm (hc 0 (Nat.zero_le _)) hk hl hp
  · intro t h j hj
    have hm' := mask_step (fill r A) (h.trans_le ht)
    have hc' := hc t (h.le.trans ht)
    rw [hm'] at hc'
    unfold pooled
    rw [hm']
    exact joint_step hq hm t hc' (fun v hv => reach_mem _ _ _ v hv) hk hl hp j hj

end PC002100

/- Backward tests for retaining only paths to selected witnesses.
   One round acts backwards on a function of the advanced configuration. -/
namespace PC002100
variable {m q k : ℕ}

noncomputable def back (q t : ℕ) (S b : Configuration m) (f : Configuration m → ℚ)
    (x : Configuration m) : ℚ := ∑ z, walk q S b (4*t) 4 x z * f z

lemma cut_back (hq : 2 ≤ q) (t : ℕ) (S b : Configuration m) (hb : exterior S b)
    (f : Configuration m → ℚ) :
    (∑ z, cutMass q (4*(t+1)) S b z * f z) =
      ∑ x, cutMass q (4*t) (reach S (4*t) 4) b x * back q t S b f x := by
  simp only [Nat.mul_add, Nat.mul_one]
  simp_rw [cone_sum hq hb (4*t) 4]
  simp only [back, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma back_le (hq : 2 ≤ q) (t : ℕ) (S b : Configuration m) (f : Configuration m → ℚ)
    {C : ℚ} (hc : 0 ≤ C) (hf : ∀ y, f y ≤ C) (x : Configuration m)
    (hx : 0 < back q t S b f x → k ≤ budget (4*t) x 4) :
    back q t S b f x ≤ decay ^ k * C := by
  by_cases h : 0 < back q t S b f x
  · have hrow := (walk_decay hq S b (4*t) 4 le_rfl x).trans (toll_mono (hx h))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hrow hc)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (hf z) (walk_nonneg _ _ _ _ _ _ _)
  · exact (le_of_not_gt h).trans (mul_nonneg (pow_pos decay_pos _).le hc)

noncomputable def suffixTest (q : ℕ) (S b : Configuration m) (f : Configuration m → ℚ)
    (t : ℕ) : ℕ → Configuration m → ℚ
  | 0 => f
  | d+1 => back q t (reach S (4*(t+1)) (4*d)) b (suffixTest q S b f (t+1) d)

lemma suffix_value (hq : 2 ≤ q) (S b : Configuration m) (hb : exterior S b)
    (f : Configuration m → ℚ) (t d : ℕ) :
    (∑ z, cutMass q (4*(t+d)) S b z * f z) =
    ∑ x, cutMass q (4*t) (reach S (4*t) (4*d)) b x * suffixTest q S b f t d x := by
  induction d generalizing t with
  | zero => simp [suffixTest, reach]
  | succ d ih =>
    have he : exterior (reach S (4*(t+1)) (4*d)) b := by
      intro u i ha hc
      apply hb u i
      · exact Bool.eq_false_iff.mpr fun hy =>
          Bool.noConfusion ((reach_mem S _ _ _ hy).symm.trans ha)
      · exact Bool.eq_false_iff.mpr fun hy =>
          Bool.noConfusion ((reach_mem S _ _ _ hy).symm.trans hc)
    rw [show t+d.succ = t+1+d by omega, ih, cut_back hq t _ _ he,
      show 4*d.succ = 4 + 4*d by omega, reach_append, show 4*t+4 = 4*(t+1) by omega]
    simp only [suffixTest]

lemma suffix_bound (hq : 2 ≤ q) (S b : Configuration m) (f : Configuration m → ℚ)
    (hf : ∀ z, f z ≤ 1) (t d : ℕ)
    (h : ∀ u l, u+l = t+d → t ≤ u → 0 < l → ∀ x,
       0 < suffixTest q S b f u l x → k ≤ budget (4*u) x 4) :
    ∀ x, suffixTest q S b f t d x ≤ (decay^k)^d := by
  induction d generalizing t with
  | zero => simpa only [suffixTest, pow_zero] using hf
  | succ d ih =>
    intro x
    have hh := ih (t+1) (by
      intro u l hu ht hl
      exact h u l (by omega) (by omega) hl)
    rw [pow_succ', suffixTest]
    exact back_le hq t _ b _ (pow_pos (pow_pos decay_pos _) _).le hh x
      (h t _ rfl le_rfl (by omega) x)

end PC002100

namespace PC002100
variable {m q s k a L : ℕ}

lemma tail_arithmetic (k a w d : ℕ) (h : 14*(w+a) ≤ d) :
    (2:ℚ)^(w*k) * (decay^k)^d ≤ (1/2)^(a*k) := by
  rw [← pow_mul]
  have h' := Nat.mul_le_mul_left k h
  have hu : decay ^ (k*d) ≤ ((1:ℚ)/2)^((w+a)*k) := by
    apply le_trans (toll_mono h')
    rw [show k * (14*(w+a)) = 14*((w+a)*k) by ring, pow_mul]
    exact pow_le_pow_left₀ (pow_pos decay_pos _).le decay14 _
  refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity)) ?_
  rw [Nat.add_mul, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

def relevant (q : ℕ) (r : Configuration m) (A : Site m → Prop)
    (f : Configuration m → ℚ) (k t d : ℕ) : Prop :=
  ∀ b ∈ labels r A, ∀ u l, u+l = t+d → t ≤ u → 0 < l → ∀ x,
    0 < suffixTest q (fill r A) b f u l x → k ≤ budget (4*u) x 4

lemma joint_tail (hq : 2 ≤ q) (r : Configuration m) (A : Site m → Prop)
    (f : Configuration m → ℚ) (hf : ∀ z, f z ≤ 1) (t d : ℕ)
    (h : relevant q r A f k t d) :
    jointMass q (4*(t+d)) r A (fill r A) f ≤ pooled q r A (t+d) t * (decay^k)^d := by
  simp only [pooled, mask, Nat.add_sub_cancel_left, jointMass, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b hb
  rw [suffix_value hq _ _ (label_exterior hb)]
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (suffix_bound hq _ _ f hf _ _ (h b hb) x)
    (cut_nonneg _ _ _ _ _)

lemma local_decay (hq : 2 ≤ q) (hm : 0 < 2*m) (r : Configuration m) (A : Site m → Prop)
    (E : Finset (Edge m)) (hk : 1 ≤ k) (hl : E.card ≤ L*k) (hp : 2*L ≤ 2^s)
    (d : ℕ) (hd : 14*(width s+a) ≤ d)
    (hc : ∀ t ≤ width s*s+d, LocalCut r A (mask (fill r A) (width s*s+d) t) E)
    (f : Configuration m → ℚ) (hf : ∀ z, f z ≤ 1) (h : relevant q r A f k (width s*s) d) :
    jointMass q (4*(width s*s+d)) r A (fill r A) f ≤ (1/2)^ (a*k) := by
  refine le_trans (joint_tail hq r A f hf _ _ h) ?_
  have h0 := pooled_bound hq hm r A _ E hk hl hp (Nat.le_add_right _ d) hc
  exact (mul_le_mul_of_nonneg_right h0 (pow_pos (pow_pos decay_pos _) _).le).trans
    (tail_arithmetic k a _ d hd)

end PC002100

/- The integer arithmetic for the two sizes in the localized construction.
   s governs the local generating function. a governs the global witness count. -/
namespace PC002100

def localBits (b : ℕ) := 16 + 2*b
def capacity (T : ℕ) := 2^14*T^2

lemma capacity_bound {T : ℕ} (h : 1 ≤ T) :
    4*(8*(4*T)+11)^2 ≤ capacity T := by
  unfold capacity
  have hu : 8 * (4*T) + 11 ≤ 43*T := by omega
  have hv := Nat.pow_le_pow_left hu 2
  nlinarith

lemma capacity_bits (b : ℕ) : 2 * capacity (2^b) ≤ 2^localBits b := by
  unfold capacity localBits
  rw [pow_add, Nat.mul_comm 2 b, pow_mul]
  ring_nf
  omega

lemma schedule_time (b : ℕ) (hb : 17 ≤ b) :
    4*(width (localBits b)*(localBits b+14)) ≤ 3*2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    have h : 4*(width (localBits (n+1))*(localBits (n+1)+14)) ≤
        2*(4*(width (localBits n)*(localBits n+14))) := by
      unfold width localBits
      nlinarith
    omega

lemma time_split (b a : ℕ) (hb : 17 ≤ b) (h : 56*a ≤ 2^b) :
    width (localBits b)*localBits b + 14*(width (localBits b)+a) ≤ 2^b := by
  have hu := schedule_time b hb
  rw [Nat.mul_add (width (localBits b))] at hu
  omega

lemma coin_limit (n a k : ℕ) (ha : 4*n ≤ 2^a) :
    (2*(n:ℚ))^k * ((1:ℚ)/2)^(a*k) ≤ (1/2)^k := by
  rw [pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_pow, one_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h : (4:ℚ)*n ≤ 2^a := by exact_mod_cast ha
  linarith

lemma finite_coins (l : ℕ) :
    (∑ i ∈ Finset.range l, ((1:ℚ)/2)^(i+1)) = 1 - (1/2)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

end PC002100

/- Closed coordinate boxes on the torus. An offset in [-d,d] is stored in [0,2d]. -/
namespace PC002100
variable {m n d l : ℕ}

def coord (d : ℕ) (a b : Fin n) : Prop :=
  ∃ i, i ≤ 2*d ∧ a.val + i ≡ b.val + d [MOD n]

def box (d : ℕ) (u v : Site m) : Prop := coord d u.1 v.1 ∧ coord d u.2 v.2

lemma coord_refl (d : ℕ) (a : Fin n) : coord d a a :=
  ⟨d, by omega, Nat.ModEq.refl _⟩

lemma box_refl (d : ℕ) (u : Site m) : box d u u :=
  ⟨coord_refl d _, coord_refl d _⟩

lemma coord_symm {a b : Fin n} (h : coord d a b) : coord d b a := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨2*d-i,by omega,?_⟩
  apply Nat.ModEq.add_right_cancel' d
  convert he.symm.add_right (2*d-i) using 1 <;> omega

lemma coord_add {a b c : Fin n} (h : coord d a b) (g : coord l b c) :
    coord (d+l) a c := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨j,hj,hf⟩ := g
  refine ⟨i+j,by omega,?_⟩
  rw [← Nat.add_assoc]
  apply (he.add_right j).trans
  convert hf.add_right d using 1 <;> omega

lemma box_symm {a b : Site m} (h : box d a b) : box d b a :=
  ⟨coord_symm h.1,coord_symm h.2⟩

lemma box_add {a b c : Site m} (h : box d a b) (g : box l b c) :
    box (d+l) a c :=
  ⟨coord_add h.1 g.1,coord_add h.2 g.2⟩

lemma box_le {a b : Site m} (h : box d a b) (hd : d ≤ l) : box l a b := by
  have g := box_add h (box_refl (l-d) b)
  rwa [Nat.add_sub_of_le hd] at g

lemma coord_step (a : Fin n) (hn : 0 < n) :
    coord 1 a ⟨(a.val+1)%n,Nat.mod_lt _ hn⟩ := by
  refine ⟨2,by decide,?_⟩
  exact (Nat.mod_modEq (a.val+1) n).symm.add_right 1

lemma edge_close (t : ℕ) (i : Gate m) :
    box 1 (matchingEdge t i).1 (matchingEdge t i).2 := by
  unfold matchingEdge
  dsimp only
  split
  · exact ⟨coord_step _ (Nat.zero_lt_of_lt i.2.isLt),coord_refl _ _⟩
  · exact ⟨coord_refl _ _,coord_step _ (Nat.zero_lt_of_lt i.2.isLt)⟩

open Classical in
noncomputable def ball (u : Site m) (d : ℕ) : Finset (Site m) :=
  Finset.univ.filter (box d u)

lemma mem_ball (u v : Site m) (d : ℕ) : v ∈ ball u d ↔ box d u v := by
  classical
  simp [ball]

lemma box_card (u : Site m) (d : ℕ) : (ball u d).card ≤ (2*d+1)^2 := by
  classical
  let B := ↥(ball u d)
  have h (v : B) := (mem_ball u v.val d).mp v.property
  choose a ha ea using (fun v : B => (h v).1)
  choose b hb eb using (fun v : B => (h v).2)
  let f : B → Fin (2*d+1) × Fin (2*d+1) :=
    fun v => (⟨a v,Nat.lt_succ_of_le (ha v)⟩,⟨b v,Nat.lt_succ_of_le (hb v)⟩)
  have hi : Function.Injective f := by
    intro v w e
    have hh : a v = a w := congrArg (fun z => z.1.val) e
    have hg : b v = b w := congrArg (fun z => z.2.val) e
    apply Subtype.ext
    apply Prod.ext
    · have h1 := ea v
      rw [hh] at h1
      exact Fin.ext ((Nat.ModEq.add_right_cancel' d (h1.symm.trans (ea w))).eq_of_lt_of_lt
        v.val.1.isLt w.val.1.isLt)
    · have h1 := eb v
      rw [hg] at h1
      exact Fin.ext ((Nat.ModEq.add_right_cancel' d (h1.symm.trans (eb w))).eq_of_lt_of_lt
        v.val.2.isLt w.val.2.isLt)
  simpa only [B, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, pow_two] using
    Fintype.card_le_of_injective f hi
end PC002100

namespace PC002100
variable {m d l : ℕ}

/-- One backward step either preserves the vertex or moves along a scheduled gate. -/
lemma grow_from (t : ℕ) (s : Configuration m) (v : Site m) (hv : grow t s v = true) :
    ∃ w, s w = true ∧ box 1 w v ∧ ∀ r b : Configuration m,
      exterior r b → r w = false → r v = false → b w = b v := by
  obtain ⟨⟨i,c⟩,rfl⟩ := (port_bijective t).surjective v
  rw [grow_port, Bool.or_eq_true] at hv
  cases c
  · rcases hv with ha|ha
    · exact ⟨_,ha,box_refl _ _,fun _ _ _ _ _ => rfl⟩
    · exact ⟨_,ha,box_symm (edge_close t i),fun _ _ h h1 h2 => (h t i h2 h1).symm⟩
  · rcases hv with ha|ha
    · exact ⟨_,ha,edge_close t i,fun _ _ h h1 h2 => h t i h1 h2⟩
    · exact ⟨_,ha,box_refl _ _,fun _ _ _ _ _ => rfl⟩

abbrev Centers (m : ℕ) := Finset (Edge m)

def near (W : Centers m) (d : ℕ) (v : Site m) : Prop := ∃ e ∈ W, box d (ends e).1 v

lemma near_le {W : Centers m} {v : Site m} (h : near W d v) (hd : d ≤ l) : near W l v := by
  obtain ⟨e,he,hb⟩ := h
  exact ⟨e,he,box_le hb hd⟩

lemma near_add {W : Centers m} {u v : Site m} (h : near W d u) (g : box l u v) :
    near W (d+l) v := by
  obtain ⟨e,he,hb⟩ := h
  exact ⟨e,he,box_add hb g⟩

open Classical in
noncomputable def core (W : Centers m) (d : ℕ) : Configuration m :=
  fun v => decide (near W d v)

def far (W : Centers m) (d : ℕ) (v : Site m) : Prop := ¬near W d v

lemma core_off (W : Centers m) (v : Site m) (h : ¬near W d v) : core W d v = false := by
  classical
  exact decide_eq_false h

lemma reach_box (W : Centers m) (S : Configuration m) (t k : ℕ)
    (h : ∀ v, S v = true → near W d v) (v : Site m) (hv : reach S t k v = true) :
    near W (d+k) v := by
  induction k generalizing t v with
  | zero => exact h v hv
  | succ k ih =>
    obtain ⟨u,hu,hb,_⟩ := grow_from t _ v hv
    exact near_add (d := d+k) (l := 1) (ih (t+1) u hu) hb

lemma fill_box (W : Centers m) (d D : ℕ) (v : Site m)
    (hv : fill (core W d) (far W (d+D)) v = true) : near W (d+D) v := by
  by_contra hn
  have h (w) (hw : far W (d+D) w) : core W d w = false :=
    core_off W w (fun hg => hw (near_le hg (by omega)))
  exact Bool.noConfusion (hv.symm.trans (anchor_off h v hn))

end PC002100

namespace PC002100
variable {m : ℕ}

lemma ambiguity (W : Centers m) (d D t k : ℕ) (v : Site m)
    (hv : reach (fill (core W d) (far W (d+D))) t k v = true)
    (hn : ¬near W (d+k) v) :
    ∃ x y, exterior (core W d) x ∧ exterior (core W d) y ∧
      sameOn (far W (d+D)) x y ∧ x v ≠ y v := by
  classical
  have hf := core_off (d := d) W v (fun h => hn (near_le h (by omega)))
  induction k generalizing t v with
  | zero =>
    rw [reach, fill, decide_eq_true_eq] at hv
    exact hv.resolve_left (by simp [hf])
  | succ k ih =>
    obtain ⟨u,hu,hb,he⟩ := grow_from t _ v hv
    have hn' : ¬near W (d+k) u := fun h => hn (near_add (d := d+k) (l := 1) h hb)
    have hf' := core_off (d := d) W u (fun h => hn' (near_le h (by omega)))
    obtain ⟨x,y,hx,hy,ha,hne⟩ := ih (t+1) u hu hn' hf'
    refine ⟨x,y,hx,hy,ha,?_⟩
    rw [← he _ _ hx hf' hf, ← he _ _ hy hf' hf]
    exact hne

lemma permanent (W : Centers m) (d D t k : ℕ) (hk : k ≤ D) (v : Site m)
    (hv : far W (d+D) v) :
    reach (fill (core W d) (far W (d+D))) t k v = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨x,y,_,_,ha,hne⟩ := ambiguity W d D t k v h (fun e => hv (near_le e (by omega)))
  exact hne (ha v hv)

noncomputable def region (W : Centers m) (d : ℕ) : Finset (Site m) :=
  W.biUnion fun e => ball (ends e).1 d

lemma region_mem (W : Centers m) (v : Site m) (d : ℕ) :
    v ∈ region W d ↔ near W d v := by
  simp only [region, Finset.mem_biUnion, mem_ball, near]

lemma region_card (W : Centers m) (d : ℕ) :
    (region W d).card ≤ (2*d+1)^2 * W.card := by
  refine le_trans Finset.card_biUnion_le ?_
  refine le_trans (Finset.sum_le_sum (fun e (_ : e ∈ W) => box_card (ends e).1 d)) ?_
  simp [mul_comm]

noncomputable def incident (V : Finset (Site m)) : Finset (Edge m) :=
  (Finset.univ ×ˢ V).image (fun p : Fin 4 × Site m => (p.1, ((ports m p.1.val).symm p.2).1))

lemma incident_bound (V : Finset (Site m)) : (incident V).card ≤ 4*V.card := by
  refine le_trans Finset.card_image_le ?_
  simp

lemma incident_port (V : Finset (Site m)) (e : Edge m) (c : Bool)
    (h : port e.1.val (e.2,c) ∈ V) : e ∈ incident V := by
  apply Finset.mem_image.mpr
  refine ⟨(e.1,ports m e.1.val (e.2,c)),Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
  simp

end PC002100

namespace PC002100
variable {m : ℕ}

noncomputable def edgePool (W : Centers m) (T : ℕ) :=
  incident (region W (4*(4*T)+5))

lemma edgePool_bound (W : Centers m) (T : ℕ) (ht : 1 ≤ T) :
    (edgePool W T).card ≤ capacity T * W.card := by
  refine (incident_bound _).trans ((Nat.mul_le_mul_left _ (region_card W _)).trans ?_)
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [show 2*(4*(4*T)+5)+1 = 8*(4*T)+11 by omega]
  exact capacity_bound ht

lemma localized (W : Centers m) (T t : ℕ) :
    let r := core W (2*(4*T)+5)
    let A := far W (2*(4*T)+5+4*T)
    LocalCut r A (mask (fill r A) T t) (edgePool W T) := by
  dsimp only
  let d := 2*(4*T)+5
  let S := fill (core W d) (far W (d+4*T))
  have h (v) (hv : mask S T t v = true) : v ∈ region W (4*(4*T)+5) := by
    rw [region_mem]
    exact near_le (reach_box W S (4*t) (4*(T-t)) (fill_box W d (4*T)) v hv)
      (by unfold d; omega)
  constructor
  · intro v hv
    exact core_off W v (fun hg => hv (near_le hg (by omega)))
  · exact permanent W _ (4*T) (4*t) (4*(T-t)) (by omega)
  · exact fun v hv => reach_mem _ _ _ v hv
  · intro e he
    constructor
    · exact Bool.eq_false_iff.mpr fun hv => he (incident_port _ e false (h _ hv))
    · exact Bool.eq_false_iff.mpr fun hv => he (incident_port _ e true (h _ hv))

end PC002100

/- The maximal separated set of surviving disagreements, after #5918 §3. -/
namespace PC002100
variable {m : ℕ}

def separated (D : ℕ) (W : Centers m) : Prop :=
  ∀ e ∈ W, ∀ f ∈ W, box (2*D+4) (ends e).1 (ends f).1 → e = f

def showsAll (W : Centers m) (x : Configuration m) : Prop :=
  ∀ e ∈ W, wall x e = true

lemma sep_insert (D : ℕ) {W : Centers m} {e : Edge m}
    (h : separated D W) (hn : ¬ near W (2*D+4) (ends e).1) :
    separated D (insert e W) := by
  intro u hu v hv hb
  rcases Finset.mem_insert.mp hu with rfl | hu' <;>
    rcases Finset.mem_insert.mp hv with rfl | hv'
  · rfl
  · exact False.elim (hn ⟨v,hv',box_symm hb⟩)
  · exact False.elim (hn ⟨u,hu',hb⟩)
  · exact h u hu' v hv' hb

lemma edge_mod (t : ℕ) (i : Gate m) : matchingEdge (t%4) i = matchingEdge t i := by
  unfold matchingEdge
  simp only [Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]

end PC002100

namespace PC002100
variable {m : ℕ}

lemma covers_exterior (D : ℕ) (x : Configuration m) (W : Centers m)
    (hc : ∀ e, wall x e = true → near W (2*D+4) (ends e).1) :
    exterior (core W (2*D+5)) x := by
  intro t i hu _
  by_contra hn
  let e : Edge m := (⟨t%4,by omega⟩,i)
  have he : ends e = matchingEdge t i := edge_mod t i
  have h := hc e (by simp [wall, he, hn])
  rw [he] at h
  have h' := near_le (l := 2*D+5) h (by omega)
  simp [core, h'] at hu

lemma packing (hm : 0 < 2*m) (D : ℕ) (x : Configuration m) (hx : varying x) :
    ∃ W : Centers m, W.Nonempty ∧ separated D W ∧ showsAll W x ∧
      exterior (core W (2*D+5)) x := by
  classical
  let C := (Finset.univ : Finset (Centers m)).filter (fun W => separated D W ∧ showsAll W x)
  have h0 : (∅ : Centers m) ∈ C := by simp [C,separated,showsAll]
  obtain ⟨W,hW,hmax⟩ := Finset.exists_max_image C Finset.card ⟨_,h0⟩
  obtain ⟨hs,hw⟩ := (Finset.mem_filter.mp hW).2
  have hcov (e) (he : wall x e = true) : near W (2*D+4) (ends e).1 := by
    by_contra hn
    have hn' : e ∉ W := fun h => hn ⟨e,h,box_refl _ _⟩
    have hi : insert e W ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,sep_insert D hs hn,?_⟩
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact he
      · exact hw _ hf
    have hle := hmax _ hi
    rw [Finset.card_insert_of_notMem hn'] at hle
    omega
  obtain ⟨e,he⟩ := varying_wall hm x hx
  obtain ⟨f,hf,_⟩ := hcov e he
  exact ⟨W,⟨f,hf⟩,hs,hw,covers_exterior D x W hcov⟩

end PC002100

/- Backward propagation of a surviving disagreement, #5918 §5. -/
namespace PC002100
variable {m q t d : ℕ}

def tracked (s x : Configuration m) (e : Edge m) : Prop :=
  s (ends e).1 = true ∧ s (ends e).2 = true ∧ wall x e = true

def visible (W : Centers m) (s x : Configuration m) (d : ℕ) : Prop :=
  ∀ e ∈ W, ∃ f, tracked s x f ∧
    box d (ends e).1 (ends f).1 ∧ box d (ends e).1 (ends f).2

lemma pin_same {s b y z : Configuration m} (h : clamp q s b y z ≠ 0)
    {v : Site m} (hv : s v = true) : y v = z v := by
  by_contra hn
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [pin,hv, Ne.symm hn])

lemma gate_equal {x y : Configuration m} (h : layerWeight q t x y ≠ 0) (i : Gate m)
    (he : x (matchingEdge t i).1 = x (matchingEdge t i).2) (c : Bool) :
    x (port t (i,c)) = y (port t (i,c)) := by
  have hh : y (matchingEdge t i).1 = x (matchingEdge t i).1 ∧
      y (matchingEdge t i).2 = x (matchingEdge t i).2 := by
    by_contra hn
    apply h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have aux {a b u v : Bool} (heq : a = b) (hne : ¬(u = a ∧ v = b)) :
        pairWeight q a b u v = 0 := by
      unfold pairWeight
      rw [ite_eq_left heq, ite_eq_right hne]
    exact aux he hn
  cases c
  · exact hh.1.symm
  · exact hh.2.symm

lemma changed {s x y : Configuration m} (h : layerWeight q t x y ≠ 0)
    (v : Site m) (hv : s v = true) (hc : x v ≠ y v) :
    ∃ f, tracked (grow t s) x f ∧ box 1 v (ends f).1 ∧ box 1 v (ends f).2 := by
  obtain ⟨⟨i,c⟩,rfl⟩ := (port_bijective t).surjective v
  let f : Edge m := (⟨t%4,by omega⟩,i)
  have he : ends f = matchingEdge t i := edge_mod t i
  have hdiff : x (matchingEdge t i).1 ≠ x (matchingEdge t i).2 :=
    fun h0 => hc (gate_equal h i h0 c)
  have hg := grow_mem t s _ hv
  rw [grow_port] at hg
  refine ⟨f,⟨?_,?_,?_⟩,?_,?_⟩
  · rw [he]
    exact (grow_port t s i false).trans hg
  · rw [he]
    exact (grow_port t s i true).trans hg
  · simp [wall, he, hdiff]
  · rw [he]
    cases c
    · exact box_refl _ _
    · exact box_symm (edge_close t i)
  · rw [he]
    cases c
    · exact edge_close t i
    · exact box_refl _ _

lemma visible_back {W : Centers m} {s b x z : Configuration m}
    (h : cutStep q t s b x z ≠ 0) (hv : visible W s z d) :
    visible W (grow t s) x (d+1) := by
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hw,hp⟩ := mul_ne_zero_iff.mp hy
  intro e he
  obtain ⟨g,⟨hu,hv',hwall⟩,hb,hb'⟩ := hv e he
  by_cases h1 : x (ends g).1 = y (ends g).1
  · by_cases h2 : x (ends g).2 = y (ends g).2
    · refine ⟨g,⟨grow_mem t _ _ hu, grow_mem t _ _ hv',?_⟩,
        box_le hb (by omega),box_le hb' (by omega)⟩
      simp only [wall, h1, h2, pin_same hp hu, pin_same hp hv']
      exact hwall
    · obtain ⟨f,hf,ha,hc⟩ := changed hw _ hv' h2
      exact ⟨f,hf,box_add hb' ha,box_add hb' hc⟩
  · obtain ⟨f,hf,ha,hc⟩ := changed hw _ hu h1
    exact ⟨f,hf,box_add hb ha,box_add hb hc⟩

end PC002100

namespace PC002100
variable {m q t d : ℕ}

lemma visible_walk {W : Centers m} {s b x z : Configuration m} (l : ℕ)
    (h : walk q s b t l x z ≠ 0) (hv : visible W s z d) :
    visible W (reach s t l) x (d+l) := by
  induction l generalizing x t with
  | zero =>
    have he : z = x := by simpa [walk] using h
    subst x
    exact hv
  | succ l ih =>
    rw [walk] at h
    obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hy
    exact visible_back h1 (ih h2)

open Classical in
noncomputable def checkWalls (W : Centers m) (z : Configuration m) : ℚ :=
  if showsAll W z then 1 else 0

lemma check_le (W : Centers m) (z : Configuration m) : checkWalls W z ≤ 1 := by
  unfold checkWalls
  split <;> norm_num

lemma visible_test (W : Centers m) {s b x : Configuration m}
    (hs : ∀ e ∈ W, s (ends e).1 = true ∧ s (ends e).2 = true)
    (h : suffixTest q s b (checkWalls W) t d x ≠ 0) :
    visible W (reach s (4*t) (4*d)) x (1+4*d) := by
  induction d generalizing t x with
  | zero =>
    have hh : showsAll W x := by
      classical
      simpa [suffixTest, checkWalls] using h
    intro e he
    simp only [Nat.mul_zero, reach, Nat.add_zero]
    exact ⟨e,⟨(hs e he).1,(hs e he).2,hh e he⟩,box_refl _ _,edge_close _ _⟩
  | succ d ih =>
    rw [suffixTest, back] at h
    obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hy
    have h3 := visible_walk 4 h1 (ih h2)
    rw [show 4*d.succ = 4+4*d by omega, reach_append, show 4*t+4 = 4*(t+1) by omega,
        show 1+(4+4*d) = 1+4*d+4 by omega]
    exact h3

lemma visible_budget {W : Centers m} {s x : Configuration m} {D : ℕ}
    (hs : separated D W) (hv : visible W s x d) (hd : d ≤ 1+D) (u : ℕ) :
    W.card ≤ budget (4*u) x 4 := by
  classical
  choose f hf using (fun e : ↥W => hv e.val e.property)
  have hi : Function.Injective f := by
    intro e g h
    have h1 := (hf e).2.1
    rw [h] at h1
    apply Subtype.ext
    exact hs e.val e.property g.val g.property
      (box_le (box_add h1 (box_symm (hf g).2.1)) (by omega))
  let S := Finset.univ.filter fun e => wall x e = true
  let j : ↥W → ↥S := fun e => ⟨f e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf e).1.2.2⟩⟩
  have hcard := Fintype.card_le_of_injective j (fun _ _ h => hi (congrArg Subtype.val h))
  rw [round_budget, Finset.sum_boole]
  simpa only [Fintype.card_coe, Nat.cast_id] using hcard

end PC002100

namespace PC002100
variable {m : ℕ}

lemma witness_relevant (q : ℕ) (W : Centers m) (t d : ℕ) (hs : separated (4*(t+d)) W) :
    let D := 4*(t+d)
    relevant q (core W (2*D+5)) (far W (2*D+5+D)) (checkWalls W) W.card t d := by
  classical
  dsimp only
  let D := 4*(t+d)
  let S := fill (core W (2*D+5)) (far W (2*D+5+D))
  have hon (v) (h : near W (2*D+5) v) : S v = true := by
    by_contra hn
    have h0 := (fill_off (Bool.eq_false_iff.mpr hn)).1
    simp [core,h] at h0
  have hall : ∀ e ∈ W, S (ends e).1 = true ∧ S (ends e).2 = true := by
    intro e he
    exact ⟨hon _ ⟨e,he,box_refl _ _⟩,hon _ ⟨e,he,box_le (edge_close _ _) (by omega)⟩⟩
  intro b _ u l hu ht hl x hx
  exact visible_budget hs (visible_test W hall hx.ne') (by omega) u

end PC002100

/- Sum over maximal collections. We may count every separated subset with a
   positive contribution. This uses the finite binomial product directly. -/
namespace PC002100
variable {m q T a b : ℕ}

noncomputable def charge (q T : ℕ) (W : Centers m) (z : Configuration m) : ℚ :=
  let D := 4*T
  let r := core W (2*D+5)
  let A := far W (2*D+5+D)
  ∑ β ∈ labels r A, cutMass q D (fill r A) β z * checkWalls W z

lemma charge_nonneg (q T : ℕ) (W : Centers m) (z : Configuration m) :
    0 ≤ charge q T W z := by
  apply Finset.sum_nonneg
  intro b _
  apply mul_nonneg (cut_nonneg _ _ _ _ _)
  unfold checkWalls
  split <;> norm_num

lemma charge_lower (q T : ℕ) (W : Centers m) (z : Configuration m) (hw : showsAll W z)
    (he : exterior (core W (2*(4*T)+5)) z) : coeff q m (4*T) z ≤ charge q T W z := by
  classical
  let D := 4*T
  let r := core W (2*D+5)
  let A := far W (2*D+5+D)
  let B := prescribed (fill r A) z
  have h : B ∈ labels r A := in_labels.mpr ⟨z,he,rfl⟩
  have ha : agrees (fill r A) B z := by
    intro v hv
    simp [B, prescribed, hv]
  have hs := Finset.single_le_sum (f := fun β => cutMass q D (fill r A) β z)
    (fun _ _ => cut_nonneg _ _ _ _ _) h
  simp only [charge, checkWalls, ite_eq_left hw, mul_one]
  exact (cut_dominates q D ha).trans hs

open Classical in
noncomputable def packs (m T : ℕ) : Finset (Centers m) :=
  (Finset.univ.erase ∅).filter (separated (4*T))

lemma charge_cover (hm : 2 ≤ m) (q T : ℕ) :
    surviving q m (4*T) ≤ ∑ W ∈ packs m T, ∑ z, charge q T W z := by
  classical
  rw [surviving, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  split
  · rename_i h
    obtain ⟨W,hw,hs,hh,he⟩ := packing (by omega : 0 < 2*m) (4*T) z h
    have hi : W ∈ packs m T :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw.ne_empty,Finset.mem_univ _⟩,hs⟩
    exact (charge_lower q T W z hh he).trans
      (Finset.single_le_sum (f := fun V => charge q T V z) (fun V _ => charge_nonneg q T V z) hi)
  · exact Finset.sum_nonneg fun V _ => charge_nonneg q T V z

lemma charge_estimate (hq : 2 ≤ q) (hm : 2 ≤ m) (W : Centers m)
    (hw : W ∈ packs m T) {s d : ℕ} (hT : T = width s*s+d)
    (ht : 1 ≤ T) (hp : 2*capacity T ≤ 2^s) (hd : 14*(width s+a) ≤ d) :
    (∑ z, charge q T W z) ≤ ((1:ℚ)/2)^(a*W.card) := by
  classical
  subst T
  obtain ⟨h0,hs⟩ := Finset.mem_filter.mp hw
  have hk := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h0).1)
  let T := width s*s+d
  let D := 4*T
  let r := core W (2*D+5)
  let A := far W (2*D+5+D)
  simp only [charge]
  rw [Finset.sum_comm]
  exact local_decay hq (by omega : 0 < 2*m) r A (edgePool W T) hk (edgePool_bound W T ht)
    hp d hd (fun t _ => localized W T t) (checkWalls W) (check_le W)
    (witness_relevant q W _ _ hs)

lemma subsets_sum {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℚ) :
    (∑ W ∈ (Finset.univ.erase (∅ : Finset ι)), p ^ W.card) =
      (1+p)^Fintype.card ι - 1 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  have h := Finset.prod_one_add (f := fun _ : ι => p) Finset.univ
  simp only [Finset.powerset_univ, Finset.prod_const, Finset.card_univ] at h
  rw [h]
  simp

lemma selected_mass (hq : 2 ≤ q) (hm : 2 ≤ m) (ha : 4*siteCount m ≤ 2^a)
    (hb : 17 ≤ b) (h : 56*a ≤ 2^b) :
    surviving q m (4*2^b) ≤ 1 := by
  classical
  let T := 2^b
  let s := localBits b
  let p := ((1:ℚ)/2)^a
  have ht : width s*s+14*(width s+a) ≤ T := time_split b a hb h
  have hq' (W : Centers m) (hw : W ∈ packs m T) :
      (∑ z, charge q T W z) ≤ p^W.card := by
    unfold p
    rw [← pow_mul]
    exact charge_estimate hq hm W hw (s := s) (d := T-width s*s)
      (by omega) (show 0 < 2^b by positivity) (capacity_bits b) (by omega)
  refine (charge_cover hm q T).trans ((Finset.sum_le_sum hq').trans ?_)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (show packs m T ⊆ Finset.univ.erase ∅ from Finset.filter_subset _ _)
    (fun _ _ _ => by unfold p; positivity)) ?_
  rw [subsets_sum, card_edges]
  have hsmall : (↑(2*siteCount m) : ℚ) * p ≤ 1/2 := by
    unfold p
    rw [div_pow, one_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hh : (4:ℚ)*siteCount m ≤ 2^a := by exact_mod_cast ha
    push_cast
    linarith
  have hz := small_power p (by unfold p; positivity) (2*siteCount m) hsmall
  linarith

end PC002100

/- The global and local estimates cover all sizes with the same natural-log
   constant. No dependence on the on-site dimension is needed.

   This is a formalization of the square-torus consequence of Jacob Damböck,
   Physics Commons #5918 §§2–7, with a dyadic mass estimate and explicit constants.
   See https://github.com/OpenRSI-Foundation/physics-commons/issues/5918
   Related qubit work with separated edges and generating functions appears in
   Cho, Go, Jeong, Lim and Oh, https://arxiv.org/abs/2612.39505.
   The result concerns the prescribed fixed cycle only. See Kangqiao Liu,
   https://github.com/OpenRSI-Foundation/physics-commons/issues/303, on
   randomized schedules. -/
namespace PC002100

lemma round_up_binary (N : ℕ) (hN : 1 < N) :
    ∃ j : ℕ, N ≤ 2^j ∧ 1 ≤ j ∧ 2^(j-1) < N := by
  have he : ∃ j : ℕ, N ≤ 2^j := ⟨N, Nat.lt_two_pow_self.le⟩
  let j := Nat.find he
  have hj : N ≤ 2^j := Nat.find_spec he
  have hpos : 1 ≤ j := by
    by_contra! h
    rw [show j = 0 by omega, pow_zero] at hj
    omega
  exact ⟨j, hj, hpos, lt_of_not_ge (Nat.find_min he (show j-1 < j by omega))⟩

lemma logarithmic_bits (n : ℕ) (hn : 16 ≤ n) :
    ∃ a : ℕ, 4*n ≤ 2^a ∧ 6 ≤ a ∧ ((a:ℝ)-3)*(2/3) ≤ Real.log n := by
  obtain ⟨a,ha,ha1,hu⟩ := round_up_binary (4*n) (by omega)
  have hl : 6 ≤ a := by
    by_contra! h
    have hi := Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) (show a ≤ 5 by omega)
    omega
  refine ⟨a,ha,hl,?_⟩
  have hn' : 0 < n := by omega
  have h : (2:ℝ)^(a-1) < 4*n := by exact_mod_cast hu
  rw [show (4:ℝ) = 2^2 by norm_num] at h
  have hlog := Real.log_le_log (by positivity) h.le
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Nat.cast_sub ha1] at hlog
  push_cast at hlog
  have h6 : (6:ℝ) ≤ a := by exact_mod_cast hl
  have h2 : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_nonneg (show 0 ≤ (a:ℝ)-3 by linarith) (sub_nonneg.mpr h2)]

lemma select_rounds (a : ℕ) :
    ∃ b : ℕ, 17 ≤ b ∧ 56*a ≤ 2^b ∧ (b = 17 ∨ 2^b ≤ 112*a) := by
  by_cases h : 56*a ≤ 2^17
  · exact ⟨17,le_rfl,h,Or.inl rfl⟩
  obtain ⟨b,hb,hb1,hu⟩ := round_up_binary (56*a) (by omega)
  have hl : 17 ≤ b := by
    by_contra! hh
    exact h (hb.trans (Nat.pow_le_pow_right (by decide) hh.le))
  refine ⟨b,hl,hb,Or.inr ?_⟩
  have hh : 2^(b-1)*2 = (2:ℕ)^b := by rw [← pow_succ, Nat.sub_add_cancel hb1]
  omega

lemma prepared {m q : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (D : ℕ)
    (hd : 16384 * Real.log (siteCount m : ℝ) ≤ (D:ℝ)) :
    ∃ u : ℕ, 0 < u ∧ 4*u ≤ D ∧ surviving q m (4*u) ≤ 1 := by
  have hn : 16 ≤ siteCount m := by
    unfold siteCount
    exact Nat.pow_le_pow_left (show 4 ≤ 2*m by omega) 2
  obtain ⟨a,ha,h6,hlog⟩ := logarithmic_bits _ hn
  have h6r : (6:ℝ) ≤ a := by exact_mod_cast h6
  by_cases hs : a ≤ 51
  · have hw : 0 < width a := by unfold width; omega
    refine ⟨width a*a+14*width a,by omega,?_, survival_halvings hq hm _ _ (global_dyadic hq hm ha)⟩
    have hsr : (a:ℝ) ≤ 51 := by exact_mod_cast hs
    have h : 4*(28*(a:ℝ)+3)*(a+14) ≤ (D:ℝ) := by
      linarith [mul_nonneg (sub_nonneg.mpr hsr) (sub_nonneg.mpr h6r)]
    rw [show 4*(width a*a+14*width a) = 4*(28*a+3)*(a+14) by unfold width; ring]
    exact_mod_cast h
  obtain ⟨b,hb,ht,hu⟩ := select_rounds a
  have h52 : (52:ℝ) ≤ a := by exact_mod_cast (show 52 ≤ a by omega)
  have hle : 4*2^b ≤ D := by
    rcases hu with rfl | hu
    · have h : (524288:ℝ) ≤ D := by linarith
      have h' : 524288 ≤ D := by exact_mod_cast h
      omega
    · have h : (448:ℝ)*a ≤ D := by linarith
      have h' : 448*a ≤ D := by exact_mod_cast h
      omega
  exact ⟨2^b, by positivity, hle, selected_mass hq hm ha hb ht⟩

theorem explicit_depth {m q : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (D : ℕ)
    (hd : 16384 * Real.log (siteCount m : ℝ) ≤ (D:ℝ)) :
    brickworkCollision q m D ≤ 2 * haarCollision q (siteCount m) := by
  obtain ⟨u,hu,hle,hs⟩ := prepared hq hm D hd
  exact collision_of_surviving hq (by omega : 0 < 4*u) hle (hs.trans (by norm_num))

end PC002100

open PC002100 in
theorem torusBrickworkAnticoncentration (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m depth : ℕ), 2 ≤ m →
        C * Real.log (siteCount m : ℝ) ≤ (depth : ℝ) →
        brickworkCollision q m depth ≤ 2 * haarCollision q (siteCount m) := by
  refine ⟨16384, by norm_num, ?_⟩
  intro m depth hm hd
  exact explicit_depth hq hm depth hd

/- A quantitative refinement after preparation. In a live configuration after
   one complete matching, the Hamming weight is even. In every subsequent
   matching the first strictly positive defect count is therefore at least two. -/
namespace PC002100
variable {q m t : ℕ}

def rate (q : ℕ) : ℚ := 2 * (q:ℚ) / ((q:ℚ)^2+1)

lemma rate_nonneg (q : ℕ) : 0 ≤ rate q := by unfold rate; positivity

lemma rate_le (hq : 2 ≤ q) : rate q ≤ 1 := (alpha_bound hq).trans (by norm_num)

lemma exact_row (q t : ℕ) (x : Configuration m) :
    (∑ y, layerWeight q t x y) = rate q ^ defects t x := by
  change (∑ y, ∏ i, pw q (bits t x i) (bits t y i)) = _
  rw [sum_bits t (fun i => pw q (bits t x i)), defects, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [pair_mass, diff]
  split <;> simp [rate]

lemma no_defects {x : Configuration m} (h : defects t x = 0) (i : Gate m) :
    x (matchingEdge t i).1 = x (matchingEdge t i).2 := by
  have hi : diff (bits t x i).1 (bits t x i).2 ≤ defects t x :=
    Finset.single_le_sum (f := fun j => diff (bits t x j).1 (bits t x j).2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h] at hi
  by_contra hn
  simp [diff,bits,hn] at hi

lemma count_true (t : ℕ) (x : Configuration m) :
    ∃ a : ℕ, dist x (fun _ => false) = defects t x + 2*a := by
  refine ⟨∑ i, if (bits t x i).1 && (bits t x i).2 then 1 else 0,?_⟩
  rw [dist_pairs t, defects, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change diff (bits t x i).1 false + diff (bits t x i).2 false = _
  generalize bits t x i = p
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

lemma output_clear {x y : Configuration m} (h : layerWeight q t x y ≠ 0) :
    defects t y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have he : (bits t y i).1 = (bits t y i).2 := by
    by_contra hn
    apply h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change pw q (bits t x i) (bits t y i) = 0
    unfold pw pairWeight
    split_ifs <;> first | rfl | grind
  simp [diff,he]

lemma two_defects {x : Configuration m} (ht : 0 < t) (hx : coeff q m t x ≠ 0)
    (hd : defects t x ≠ 0) : 2 ≤ defects t x := by
  cases t with
  | zero => omega
  | succ t =>
    rw [coeff] at hx
    obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨a,ha⟩ := count_true t x
    obtain ⟨b,hb⟩ := count_true (t+1) x
    rw [output_clear (mul_ne_zero_iff.mp hy).2] at ha
    omega

end PC002100

namespace PC002100
variable {q m : ℕ}

open Classical in
noncomputable def firstCost (q t k : ℕ) (x : Configuration m) : ℚ :=
  if varying x then if budget t x k = 0 then 1 else rate q ^ 2 else 0

lemma first_le (hq : 2 ≤ q) (t k : ℕ) (x : Configuration m) : firstCost q t k x ≤ 1 := by
  unfold firstCost
  split_ifs
  · exact le_rfl
  · exact pow_le_one₀ (rate_nonneg _) (rate_le hq)
  · norm_num

lemma first_step (hq : 2 ≤ q) (m t k : ℕ) (ht : 0 < t) :
    (∑ y : Configuration m, coeff q m (t+1) y * firstCost q (t+1) k y) ≤
      ∑ x, coeff q m t x * firstCost q t (k+1) x := by
  classical
  rw [transfer]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : coeff q m t x = 0
  · simp [hx]
  apply mul_le_mul_of_nonneg_left _ (coeff_nonneg _ _ _)
  by_cases h : defects t x = 0
  · have he : ∀ y, layerWeight q t x y ≠ 0 → x = y := by
      intro y hy
      funext v
      obtain ⟨⟨i,c⟩,rfl⟩ := (port_bijective t).surjective v
      exact gate_equal hy i (no_defects h i) c
    have hr : (∑ y, layerWeight q t x y) = 1 := by rw [exact_row, h, pow_zero]
    apply le_of_eq
    calc
      _ = ∑ y, layerWeight q t x y * firstCost q t (k+1) x := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hg : layerWeight q t x y = 0
        · simp [hg]
        rw [← he y hg]
        simp [firstCost,budget,h]
      _ = _ := by rw [← Finset.sum_mul,hr,one_mul]
  have hv : varying x := by
    constructor <;> intro hc <;> subst x <;> simp [defects,diff,bits] at h
  rw [firstCost, ite_eq_left hv, ite_eq_right (show budget t x (k+1) ≠ 0 by rw [budget]; omega)]
  refine le_trans (Finset.sum_le_sum (fun y _ => mul_le_of_le_one_right
    (layer_nonneg q t x y) (first_le hq (t+1) k y))) ?_
  rw [exact_row]
  exact pow_le_pow_of_le_one (rate_nonneg _) (rate_le hq) (two_defects ht hx h)

lemma paired_cycle (hq : 2 ≤ q) (hm : 2 ≤ m) (u : ℕ) (hu : 0 < u) :
    surviving q m (4*(u+1)) ≤ rate q ^ 2 * surviving q m (4*u) := by
  classical
  let t := 4*u
  have ht : 0 < t := by unfold t; omega
  have h := (((first_step hq m (t+3) 0 (by omega)).trans
    (first_step hq m (t+2) 1 (by omega))).trans (first_step hq m (t+1) 2 (by omega))).trans
      (first_step hq m t 3 ht)
  rw [Nat.mul_add,Nat.mul_one]
  change surviving q m (t+4) ≤ _ * surviving q m t
  refine le_trans (b := ∑ x : Configuration m, coeff q m (t+4) x * firstCost q (t+4) 0 x)
    (by simp [surviving,firstCost,budget,mul_ite]) (h.trans ?_)
  rw [surviving,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hv : varying x
  · have hp : budget t x 4 ≠ 0 := Nat.ne_of_gt (budget_pos (by omega) x hv u)
    simp [firstCost,hv,hp,mul_comm]
  · simp [firstCost,hv]

lemma paired_tail (hq : 2 ≤ q) (hm : 2 ≤ m) (u k : ℕ) (hu : 0 < u)
    (hs : surviving q m (4*u) ≤ 1) :
    surviving q m (4*(u+k)) ≤ (rate q ^ 2)^k := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ']
    exact (paired_cycle hq hm (u+k) (by omega)).trans
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

/-- After the uniform logarithmic threshold, each additional four layers
    shrink the certified relative-error bound by a factor (2q/(q²+1))². -/
theorem relative_error {D k : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hd : 16384 * Real.log (siteCount m : ℝ) + 4*(k:ℝ) ≤ (D:ℝ)) :
    haarCollision q (siteCount m) ≤ brickworkCollision q m D ∧
    brickworkCollision q m D ≤
      (1 + (rate q ^ 2)^k / 2) * haarCollision q (siteCount m) := by
  have hpos := Real.log_nonneg (show (1:ℝ) ≤ siteCount m by
    exact_mod_cast (show 1 ≤ siteCount m by unfold siteCount; nlinarith))
  have hD : 4*k ≤ D := by exact_mod_cast (show 4*(k:ℝ) ≤ D by linarith)
  obtain ⟨u,hu,hle,hs⟩ := prepared hq hm (D-4*k) (by
    rw [Nat.cast_sub hD]
    push_cast
    linarith)
  have hle' : 4*(u+k) ≤ D := by omega
  refine ⟨haar_lower hq m D (by omega), (collision_antitone hq m hle').trans ?_⟩
  have he := (excess_le hq m (4*(u+k)) (by omega)).trans (paired_tail hq hm u k hu hs)
  rw [haarCollision, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  linarith only [he]

end PC002100

#print axioms PC002100.local_decay
#print axioms PC002100.time_split
#print axioms PC002100.box_card
#print axioms PC002100.localized
#print axioms PC002100.witness_relevant
#print axioms PC002100.selected_mass
#print axioms PC002100.explicit_depth
#print axioms torusBrickworkAnticoncentration
#print axioms PC002100.paired_cycle
#print axioms PC002100.relative_error

#print axioms PC002100.collision_antitone
#print axioms PC002100.excess_identity
#print axioms PC002100.haar_lower
#print axioms PC002100.cut_bound
#print axioms PC002100.cut_initial
#print axioms PC002100.cone_sum
#print axioms PC002100.walk_decay
#print axioms PC002100.round_mass
#print axioms PC002100.linear_depth
#print axioms PC002100.log_squared_depth
