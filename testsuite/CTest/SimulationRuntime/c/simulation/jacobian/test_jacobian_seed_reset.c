#include "simulation/jacobian_util.h"
#include <stdio.h>

/* Reverse evaluation of a 3-by-4 Jacobian with an intermediate derivative seed. */
static int evalRow(DATA *data, threadData_t *threadData, JACOBIAN *jac, JACOBIAN *parent)
{
  (void)data;
  (void)threadData;
  (void)parent;
  jac->seedVarsAdj[2] += 2.0 * jac->seedVarsAdj[0];
  jac->resultVarsAdj[0] += jac->seedVarsAdj[0] + 3.0 * jac->seedVarsAdj[1] + 5.0 * jac->seedVarsAdj[2];
  jac->resultVarsAdj[1] += 4.0 * jac->seedVarsAdj[1] + 6.0 * jac->seedVarsAdj[2];
  jac->resultVarsAdj[2] += 2.0 * jac->seedVarsAdj[0] + 7.0 * jac->seedVarsAdj[2];
  jac->resultVarsAdj[3] += 2.0 * jac->seedVarsAdj[0] + jac->seedVarsAdj[1];
  return 0;
}

static int evalColumn(DATA *data, threadData_t *threadData, JACOBIAN *jac, JACOBIAN *parent)
{
  (void)data;
  (void)threadData;
  (void)parent;
  jac->resultVars[0] = 11.0 * jac->seedVars[0] + 12.0 * jac->seedVars[1] + 16.0 * jac->seedVars[2] + 2.0 * jac->seedVars[3];
  jac->resultVars[1] = 3.0 * jac->seedVars[0] + 4.0 * jac->seedVars[1] + jac->seedVars[3];
  jac->resultVars[2] = 5.0 * jac->seedVars[0] + 6.0 * jac->seedVars[1] + 7.0 * jac->seedVars[2];
  return 0;
}

static int checkValues(const char *name, const modelica_real *actual, const modelica_real *expected, int size)
{
  int i;
  for (i = 0; i < size; i++) {
    if (actual[i] != expected[i]) {
      fprintf(stderr, "%s[%d]: expected %g, got %g\n", name, i, expected[i], actual[i]);
      return 1;
    }
  }
  return 0;
}

static int testJacobian(modelica_boolean bidirectional, modelica_boolean dense)
{
  unsigned int rowLead[] = {0, 4, 8, 12}, rowIndex[] = {0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3}, rowColors[] = {1, 2, 3};
  unsigned int colLead[] = {0, 3, 6, 9, 12}, colIndex[] = {0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2}, colColors[] = {1, 2, 3, 4};
  unsigned int map[] = {0, 3, 6, 9, 1, 4, 7, 10, 2, 5, 8, 11};
  unsigned char recoverMask[] = {1, 3, 3, 2, 0, 2, 2, 2, 0, 2, 2, 2};
  SPARSE_PATTERN rows = {12, rowLead, rowIndex, rowColors, 3, 3};
  SPARSE_PATTERN cols = {12, colLead, colIndex, colColors, 4, 4};
  modelica_real rowSeeds[] = {17.0, 19.0, 23.0}, rowResults[] = {0.0, 0.0, 0.0, 0.0}, rowTmp[] = {0.0};
  modelica_real colSeeds[] = {0.0, 0.0, 0.0, 0.0}, colResults[] = {0.0, 0.0, 0.0}, colTmp[] = {0.0};
  const modelica_real expected[] = {11.0, 3.0, 5.0, 12.0, 4.0, 6.0, 16.0, 0.0, 7.0, 2.0, 1.0, 0.0};
  const modelica_real zeroSeeds[] = {0.0, 0.0, 0.0};
  modelica_real matrix[12] = {0.0};
  JACOBIAN adj = {0}, fwd = {0};
  int run;

  adj.sizeCols = 4;
  adj.sizeRows = 3;
  adj.sizeTmpVarsAdj = 1;
  adj.seedVarsAdj = rowSeeds;
  adj.resultVarsAdj = rowResults;
  adj.tmpVarsAdj = rowTmp;
  adj.sparsePatternT = &rows;
  adj.sparsePattern = &cols;
  adj.evalRow = evalRow;
  adj.csrToCscMap = map;

  fwd.sizeCols = 4;
  fwd.sizeRows = 3;
  fwd.sizeTmpVars = 1;
  fwd.seedVars = colSeeds;
  fwd.resultVars = colResults;
  fwd.tmpVars = colTmp;
  fwd.sparsePattern = &cols;
  fwd.evalColumn = evalColumn;
  fwd.sizeTmpVarsAdj = 1;
  fwd.seedVarsAdj = rowSeeds;
  fwd.resultVarsAdj = rowResults;
  fwd.tmpVarsAdj = rowTmp;
  fwd.sparsePatternT = &rows;
  fwd.evalRow = evalRow;
  fwd.recoverMask = recoverMask;
  fwd.csrToCscMap = map;

  for (run = 0; run < 2; run++) {
    if (bidirectional) {
      evalJacobian(NULL, NULL, &fwd, NULL, matrix, dense);
    } else {
      evalJacobian(NULL, NULL, &adj, NULL, matrix, dense);
    }
    if (checkValues(bidirectional ? "bidirectional" : "row", matrix, expected, 12) ||
      checkValues("seeds after evaluation", rowSeeds, zeroSeeds, 3)) {
      return 1;
    }
  }
  return 0;
}

int main(void)
{
  int failed = 0;
  failed |= testJacobian(0, 1);
  failed |= testJacobian(0, 0);
  failed |= testJacobian(1, 1);
  failed |= testJacobian(1, 0);
  return failed;
}