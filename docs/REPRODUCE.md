# Reproducing the candidate · 复现指南

Use Python 3.10+, Git, Lean and Lake 4.24.0. Install the toolchain named in [lean-toolchain](../six/lean-toolchain). The online checks fetch pinned dependencies including Mathlib. The full computations also require a C99 compiler. Review the scripts before running them.

Start in the repository root. Keep the input trees pristine. Each command that creates a work directory needs a fresh destination. Substitute python3 where applicable.

## One game

```sh
cd six
python -IBS -X utf8 VERIFY.py
python -IBS -X utf8 six.py
python -IBS -X utf8 REVIEW.py --work ../../six-review
cd ..
```

The first two commands need only Python. The third checks the Lean declarations against the [reference output](../six/lean.txt) and compares the finite computation.

## Library

```sh
cd library
python -IBS -X utf8 VERIFY.py
python -IBS -X utf8 REBUILD.py --work ../../library-review
python -IBS -X utf8 RUN.py --c --cc cc --evidence ../../finite-review
```

The library contains 147 submodules plus an aggregate import. Audit.lean requests 202 pairs of declaration and axiom reports. The separate finite suite has 17 Python and two C checks. We excluded the optional extension and its dedicated tests. Earlier inventories for the larger internal package do not describe this tree.

The scripts create separate outputs. A manifest match verifies file consistency only. Read [coverage](../library/docs/CLAIMS.md) before interpreting any log. On 2026-12-27, [run 52114087026](https://github.com/Y0uYo-U/project-hypercube/actions/runs/52114087026) passed all three jobs on GitHub-hosted Ubuntu 24.04 at commit `5c59249`. The single-file proof, library build with 202 declaration checks, and 19 finite computations all passed. The run used upstream dependency caches. Access to the logs depends on repository permissions. The [manual Linux workflow](../.github/workflows/review.yml) pins the [elan 4.5.0 installer](https://github.com/leanprover/elan/releases/tag/v4.5.0) by SHA-256. It installs the version in lean-toolchain. The optional manual workflow uses hosted runners. Review the workflow, network use and billing before triggering it.

## 中文说明

从仓库根目录依次运行上面的命令。六位门前两步只需 Python，第三步会下载依赖并用 Lean 核验。完整库另需 C99 编译器。每次重试都要换一个未使用的工作目录。不要在源目录内留下编译产物。

本版有 147 个子模块和一个总入口，核查 202 组声明与公理，另有 17 项 Python 和 2 项 C 检查。旧版完整工程的验证数字不适用于本版。[Linux 工作流](../.github/workflows/review.yml) 校验 elan 安装包的 SHA-256，再安装指定版本的 Lean。2026 年 12 月 27 日，提交 `5c59249` 在 GitHub 托管的 Ubuntu 24.04 上完成了[首次验证](https://github.com/Y0uYo-U/project-hypercube/actions/runs/52114087026)。单文件证明、完整库构建及 202 组声明检查、19 项有限计算均通过。构建使用上游依赖缓存。查看日志需要相应的仓库访问权限。
