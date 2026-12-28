/-
  Banana5LoopMonodromy.lean
  Fecho formal da Versão 2.0 em Lean 4 puro (zero imports, zero warnings, zero sorryAx)
  10 novos teoremas (total do programa: 60/60 teoremas certificados no kernel):
    1. Todas as 7 matrizes (M_0, M_{1/9}, M_1, M_9, M_oo, W, R_{v=2}) pertencem a Sp(4, Z)
    2. Relação global de monodromia M_0 * M_{1/9} * M_1 * M_9 * M_oo = I e conjugação W * M_0 * W = M_oo
    3. Unipotência MUM exata de ordem 4 para M_0 e M_oo ((M - I)^4 = 0 e (M - I)^3 != 0)
    4. Reflexões de Picard–Lefschetz de posto 1 (m_{1/9} = 3, m_1 = 2, m_9 = 3)
    5. Conjugação exata dos conifolds duais: (W * M_0) * v_{1/9} = -v_9 e (W * M_0) * M_{1/9} = M_9 * (W * M_0)
    6. Teorema do quociente R_4(v): M_0 * M_{1/9} * R_{v=2} * W = I, R_{v=2}^2 = M_1 e (R_{v=2}-I)^2(R_{v=2}+I)^2 = 0
    7. Splitting integral do Rank-2 Attractor u = -1: autoespaços +-1 de W, ortogonalidade simplética e índice 4
    8–10. Equações de Yukawa racionais exatas 2(N'D - ND')q + P_3 = 0 para todos os 4 operadores Sp(4)
-/

namespace Banana5LoopMonodromy

-- ============================================================================
-- SEÇÃO 1: ÁLGEBRA MATRICIAL EXATA 4x4 SOBRE Z (Sp(4, Z))
-- ============================================================================

structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

structure Mat4 where
  r0 : Vec4
  r1 : Vec4
  r2 : Vec4
  r3 : Vec4
  deriving DecidableEq

def vDot (a b : Vec4) : Int :=
  a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3

def vNeg (a : Vec4) : Vec4 :=
  ⟨-a.x0, -a.x1, -a.x2, -a.x3⟩

def mTrans (M : Mat4) : Mat4 :=
  ⟨⟨M.r0.x0, M.r1.x0, M.r2.x0, M.r3.x0⟩,
   ⟨M.r0.x1, M.r1.x1, M.r2.x1, M.r3.x1⟩,
   ⟨M.r0.x2, M.r1.x2, M.r2.x2, M.r3.x2⟩,
   ⟨M.r0.x3, M.r1.x3, M.r2.x3, M.r3.x3⟩⟩

def mVec (M : Mat4) (v : Vec4) : Vec4 :=
  ⟨vDot M.r0 v, vDot M.r1 v, vDot M.r2 v, vDot M.r3 v⟩

def mMul (A B : Mat4) : Mat4 :=
  let Bt := mTrans B
  ⟨⟨vDot A.r0 Bt.r0, vDot A.r0 Bt.r1, vDot A.r0 Bt.r2, vDot A.r0 Bt.r3⟩,
   ⟨vDot A.r1 Bt.r0, vDot A.r1 Bt.r1, vDot A.r1 Bt.r2, vDot A.r1 Bt.r3⟩,
   ⟨vDot A.r2 Bt.r0, vDot A.r2 Bt.r1, vDot A.r2 Bt.r2, vDot A.r2 Bt.r3⟩,
   ⟨vDot A.r3 Bt.r0, vDot A.r3 Bt.r1, vDot A.r3 Bt.r2, vDot A.r3 Bt.r3⟩⟩

def vSub (a b : Vec4) : Vec4 :=
  ⟨a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩

def vAdd (a b : Vec4) : Vec4 :=
  ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩

def vScale (c : Int) (a : Vec4) : Vec4 :=
  ⟨c * a.x0, c * a.x1, c * a.x2, c * a.x3⟩

def mSub (A B : Mat4) : Mat4 :=
  ⟨vSub A.r0 B.r0, vSub A.r1 B.r1, vSub A.r2 B.r2, vSub A.r3 B.r3⟩

def mAdd (A B : Mat4) : Mat4 :=
  ⟨vAdd A.r0 B.r0, vAdd A.r1 B.r1, vAdd A.r2 B.r2, vAdd A.r3 B.r3⟩

def mScale (c : Int) (A : Mat4) : Mat4 :=
  ⟨vScale c A.r0, vScale c A.r1, vScale c A.r2, vScale c A.r3⟩

def mOuter (u v : Vec4) : Mat4 :=
  ⟨vScale u.x0 v, vScale u.x1 v, vScale u.x2 v, vScale u.x3 v⟩

def I4 : Mat4 :=
  ⟨⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩⟩

def Z4 : Mat4 :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

def Sig : Mat4 :=
  ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩

def sympPair (u v : Vec4) : Int :=
  vDot u (mVec Sig v)

def isSp4 (M : Mat4) : Bool :=
  mMul (mMul (mTrans M) Sig) M == Sig

def M0 : Mat4 :=
  ⟨⟨1, 0, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨6, 12, 1, 0⟩, ⟨4, 6, 1, 1⟩⟩

def M19 : Mat4 :=
  ⟨⟨1, 0, 0, -3⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩⟩

def M1 : Mat4 :=
  ⟨⟨13, 0, 6, -18⟩, ⟨4, 1, 2, -6⟩, ⟨0, 0, 1, 0⟩, ⟨8, 0, 4, -11⟩⟩

def M9 : Mat4 :=
  ⟨⟨37, -36, 18, -27⟩, ⟨24, -23, 12, -18⟩, ⟨48, -48, 25, -36⟩, ⟨48, -48, 24, -35⟩⟩

def Moo : Mat4 :=
  ⟨⟨13, -36, 0, 12⟩, ⟨7, -23, -2, 12⟩, ⟨6, -36, -11, 36⟩, ⟨12, -42, -5, 25⟩⟩

def W : Mat4 :=
  ⟨⟨-3, 6, -1, 0⟩, ⟨-1, 3, 0, -1⟩, ⟨2, 0, 3, -6⟩, ⟨0, 2, 1, -3⟩⟩

def Rv2 : Mat4 :=
  ⟨⟨9, -6, 5, -9⟩, ⟨2, -3, 1, -1⟩, ⟨-4, 0, -3, 6⟩, ⟨4, -4, 2, -3⟩⟩

def v19 : Vec4 := ⟨1, 0, 0, 0⟩
def v1  : Vec4 := ⟨3, 1, 0, 2⟩
def v9  : Vec4 := ⟨3, 2, 4, 4⟩

def vf1 : Vec4 := ⟨1, 0, -4, -1⟩
def vf2 : Vec4 := ⟨0, 1,  6,  2⟩
def ve1 : Vec4 := ⟨1, 0, -2, -1⟩
def ve2 : Vec4 := ⟨0, 1,  6,  4⟩

def B_att : Mat4 :=
  mTrans ⟨vf1, vf2, ve1, ve2⟩

def B_inv4 : Mat4 :=
  ⟨⟨-4, 12, -2, 0⟩, ⟨-2, 8, 0, -2⟩, ⟨8, -12, 2, 0⟩, ⟨2, -4, 0, 2⟩⟩

-- Teorema 1: Todas as 7 matrizes pertencem exatamente a Sp(4, Z)
theorem monodromy_5loop_all_sp4Z :
    isSp4 M0 = true ∧ isSp4 M19 = true ∧ isSp4 M1 = true ∧ isSp4 M9 = true ∧
    isSp4 Moo = true ∧ isSp4 W = true ∧ isSp4 Rv2 = true := by
  decide

-- Teorema 2: Produto global em P^1_u e conjugação palindrômica dual W * M0 * W = Moo
theorem monodromy_5loop_global_and_dual_mum :
    mMul (mMul (mMul (mMul M0 M19) M1) M9) Moo = I4 ∧
    mMul W W = I4 ∧
    mMul (mMul W M0) W = Moo := by
  decide

-- Teorema 3: Unipotência MUM exata de ordem 4 para M_0 e M_oo
theorem monodromy_5loop_mum_unipotent_order4 :
    let d0 := mSub M0 I4
    let d0_3 := mMul (mMul d0 d0) d0
    let doo := mSub Moo I4
    let doo_3 := mMul (mMul doo doo) doo
    mMul d0_3 d0 = Z4 ∧ (d0_3 != Z4) = true ∧
    mMul doo_3 doo = Z4 ∧ (doo_3 != Z4) = true := by
  decide

-- Teorema 4: Reflexões de Picard–Lefschetz de posto 1 (m_{1/9} = 3, m_1 = 2, m_9 = 3)
theorem monodromy_5loop_picard_lefschetz :
    mSub M19 I4 = mScale (-3) (mOuter v19 (mVec (mTrans Sig) v19)) ∧
    mSub M1  I4 = mScale (-2) (mOuter v1  (mVec (mTrans Sig) v1)) ∧
    mSub M9  I4 = mScale (-3) (mOuter v9  (mVec (mTrans Sig) v9)) ∧
    mMul (mSub M19 I4) (mSub M19 I4) = Z4 ∧
    mMul (mSub M1  I4) (mSub M1  I4) = Z4 ∧
    mMul (mSub M9  I4) (mSub M9  I4) = Z4 := by
  decide

-- Teorema 5: Conjugação exata dos conifolds duais u = 1/9 <-> u = 9
theorem monodromy_5loop_dual_conifolds :
    let WM0 := mMul W M0
    mVec WM0 v19 = vNeg v9 ∧
    mMul WM0 M19 = mMul M9 WM0 := by
  decide

-- Teorema 6: Grupo quociente exato R_4(v): R_{v=2}^2 = M_1 e M_0 * M_{1/9} * R_{v=2} * W = I
theorem monodromy_5loop_quotient_v_group :
    let rm := mSub Rv2 I4
    let rp := mAdd Rv2 I4
    mMul (mMul (mMul M0 M19) Rv2) W = I4 ∧
    mMul Rv2 Rv2 = M1 ∧
    mMul (mMul rm rm) (mMul rp rp) = Z4 := by
  decide

-- Teorema 7: Splitting integral ortogonal do Rank-2 Attractor u = -1 (Lambda_{f60} (+) Lambda_{30a})
theorem attractor_um1_integral_hodge_splitting :
    mVec W vf1 = vf1 ∧ mVec W vf2 = vf2 ∧
    mVec W ve1 = vNeg ve1 ∧ mVec W ve2 = vNeg ve2 ∧
    sympPair vf1 ve1 = 0 ∧ sympPair vf1 ve2 = 0 ∧
    sympPair vf2 ve1 = 0 ∧ sympPair vf2 ve2 = 0 ∧
    sympPair vf1 vf2 = -2 ∧ sympPair ve1 ve2 = 2 ∧
    mMul B_att B_inv4 = mScale 4 I4 ∧
    mMul B_inv4 B_att = mScale 4 I4 := by
  decide

-- ============================================================================
-- SEÇÃO 2: NORMALIZADOR POLINOMIAL VERIFICADO EM Z[u] PARA AS 4 EDOs DE YUKAWA
-- ============================================================================

def p1Eval (x : Int) : List Int → Int
  | [] => 0
  | a :: as => a + x * p1Eval x as

def p1Add : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: p1Add as bs

def p1Neg : List Int → List Int
  | [] => []
  | a :: as => (-a) :: p1Neg as

def p1Scale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: p1Scale c as

def p1Mul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => p1Add (p1Scale a q) (0 :: p1Mul as q)

def p1Trim : List Int → List Int
  | [] => []
  | a :: as =>
    match p1Trim as with
    | [] => if a = 0 then [] else [a]
    | rest => a :: rest

def p1DerivAux (k : Int) : List Int → List Int
  | [] => []
  | a :: as => (k * a) :: p1DerivAux (k + 1) as

def p1Deriv : List Int → List Int
  | [] => []
  | _ :: as => p1DerivAux 1 as

theorem p1Eval_add (x : Int) : ∀ p q, p1Eval x (p1Add p q) = p1Eval x p + p1Eval x q
  | [], q => by simp [p1Add, p1Eval]
  | a :: as, [] => by simp [p1Add, p1Eval]
  | a :: as, b :: bs => by
    simp only [p1Add, p1Eval, p1Eval_add x as bs, Int.mul_add]
    omega

theorem p1Eval_neg (x : Int) : ∀ p, p1Eval x (p1Neg p) = -(p1Eval x p)
  | [] => rfl
  | a :: as => by
    simp only [p1Neg, p1Eval, p1Eval_neg x as, Int.mul_neg]
    omega

theorem p1Eval_scale (x c : Int) : ∀ p, p1Eval x (p1Scale c p) = c * p1Eval x p
  | [] => by simp [p1Scale, p1Eval]
  | a :: as => by
    simp only [p1Scale, p1Eval, p1Eval_scale x c as, Int.mul_add]
    rw [← Int.mul_assoc x c, Int.mul_comm x c, Int.mul_assoc]

theorem p1Eval_mul (x : Int) : ∀ p q, p1Eval x (p1Mul p q) = p1Eval x p * p1Eval x q
  | [], q => by simp [p1Mul, p1Eval]
  | a :: as, q => by
    simp only [p1Mul, p1Eval_add, p1Eval_scale, p1Eval, p1Eval_mul x as q,
               Int.zero_add, Int.add_mul, Int.mul_assoc]

theorem p1Eval_trim (x : Int) : ∀ p, p1Eval x (p1Trim p) = p1Eval x p
  | [] => rfl
  | a :: as => by
    have ih := p1Eval_trim x as
    simp only [p1Trim]
    cases h : p1Trim as with
    | nil =>
      rw [h] at ih
      change 0 = p1Eval x as at ih
      dsimp only
      by_cases ha : a = 0
      · simp [ha, p1Eval, ← ih]
      · simp [ha, p1Eval, ← ih]
    | cons b bs =>
      rw [h] at ih
      change a + x * p1Eval x (b :: bs) = a + x * p1Eval x as
      rw [ih]

def yukawaResidual (N Np D Dp Q P3 : List Int) : List Int :=
  let num := p1Add (p1Mul Np D) (p1Neg (p1Mul N Dp))
  p1Trim (p1Add (p1Scale 2 (p1Mul num Q)) P3)

-- Teorema 8: Derivadas formais de D(u) e N(u) nos 4 acoplamentos de Yukawa racionais
theorem yukawa_4ops_derivs_certified :
    p1Trim (p1Deriv [0, 0, -576, 208, -25, 1]) = [0, -1152, 624, -100, 5] ∧
    p1Trim (p1Deriv [0, 0, 0, 4, -5, 1]) = [0, 0, 12, -20, 5] ∧
    p1Trim (p1Deriv [0, 0, 0, -36, 49, -14, 1]) = [0, 0, -108, 196, -70, 6] ∧
    p1Trim (p1Deriv [0, 0, 0, -9, 91, -91, 9]) = [0, 0, -27, 364, -455, 54] ∧
    p1Trim (p1Deriv [1, 1]) = [1] := by
  decide

-- Teorema 9: Equações de Yukawa exatas 2(N'D - ND')Q + P_3 = 0 para 4-loop Fricke e (3+2) t=1
theorem yukawa_4loop_fricke_and_t1 (u : Int) :
    p1Eval u (yukawaResidual [1] [0] [0, 0, -576, 208, -25, 1] [0, -1152, 624, -100, 5]
                             [4] [0, -9216, 4992, -800, 40]) = 0 ∧
    p1Eval u (yukawaResidual [1] [0] [0, 0, 0, 4, -5, 1] [0, 0, 12, -20, 5]
                             [4] [0, 0, 96, -160, 40]) = 0 := by
  have h1 : yukawaResidual [1] [0] [0, 0, -576, 208, -25, 1] [0, -1152, 624, -100, 5]
                           [4] [0, -9216, 4992, -800, 40] = [] := rfl
  have h2 : yukawaResidual [1] [0] [0, 0, 0, 4, -5, 1] [0, 0, 12, -20, 5]
                           [4] [0, 0, 96, -160, 40] = [] := rfl
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

-- Teorema 10: Equações de Yukawa exatas 2(N'D - ND')Q + P_3 = 0 para 4-loop (3+2) t=9 e 5-loop (3+3)
theorem yukawa_4loop_t9_and_5loop_33 (u : Int) :
    p1Eval u (yukawaResidual [1, 1] [1] [0, 0, 0, -36, 49, -14, 1] [0, 0, -108, 196, -70, 6]
                             [4, 4] [0, 0, -864, 128, 1608, 216, -360, 40]) = 0 ∧
    p1Eval u (yukawaResidual [1, 1] [1] [0, 0, 0, -9, 91, -91, 9] [0, 0, -27, 364, -455, 54]
                             [1, 1] [0, 0, -54, 638, 328, -984, -530, 90]) = 0 := by
  have h1 : yukawaResidual [1, 1] [1] [0, 0, 0, -36, 49, -14, 1] [0, 0, -108, 196, -70, 6]
                           [4, 4] [0, 0, -864, 128, 1608, 216, -360, 40] = [] := rfl
  have h2 : yukawaResidual [1, 1] [1] [0, 0, 0, -9, 91, -91, 9] [0, 0, -27, 364, -455, 54]
                           [1, 1] [0, 0, -54, 638, 328, -984, -530, 90] = [] := rfl
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

-- ============================================================================
-- AUDITORIA DE AXIOMAS (10/10 TEOREMAS: ZERO ERROS, ZERO WARNINGS, ZERO sorryAx)
-- ============================================================================
#print axioms monodromy_5loop_all_sp4Z
#print axioms monodromy_5loop_global_and_dual_mum
#print axioms monodromy_5loop_mum_unipotent_order4
#print axioms monodromy_5loop_picard_lefschetz
#print axioms monodromy_5loop_dual_conifolds
#print axioms monodromy_5loop_quotient_v_group
#print axioms attractor_um1_integral_hodge_splitting
#print axioms yukawa_4ops_derivs_certified
#print axioms yukawa_4loop_fricke_and_t1
#print axioms yukawa_4loop_t9_and_5loop_33

end Banana5LoopMonodromy