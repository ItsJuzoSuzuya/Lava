-- Lava support for Neovim 0.11+: filetype, syntax and the language server.
--
-- Load it from your config, for example in ~/.config/nvim/plugin/lava.lua:
--
--   dofile("/home/nick/Lava/editors/nvim/lava.lua")
--
-- The server is the `lava` command if it's installed, otherwise the release
-- build of this repository (`cargo build --release`).

local root = vim.fn.fnamemodify(debug.getinfo(1, "S").source:sub(2), ":h:h:h")

-- Syntax highlighting and buffer settings live next to this file
vim.opt.runtimepath:append(root .. "/editors/nvim")
vim.filetype.add({ extension = { lv = "lava" } })

local has_cmp, cmp_lsp = pcall(require, "cmp_nvim_lsp")

vim.lsp.config("lava", {
  cmd = { vim.fn.executable("lava") == 1 and "lava" or root .. "/target/release/lava", "lsp" },
  filetypes = { "lava" },
  root_markers = { "main.lv", ".git" },
  capabilities = has_cmp and cmp_lsp.default_capabilities() or nil,
  -- Errors before warnings in signs, virtual text and floats of Lava files
  on_init = function(client)
    vim.diagnostic.config({ severity_sort = true }, vim.lsp.diagnostic.get_namespace(client.id))
  end,
  -- `copy` before struct copies that matter, like `mut s = copy self.span`.
  -- `K` shows the type and docs of what's under the cursor
  on_attach = function(_, bufnr)
    vim.lsp.inlay_hint.enable(true, { bufnr = bufnr })
    vim.keymap.set("n", "K", function() vim.lsp.buf.hover({ border = "rounded" }) end,
      { buffer = bufnr, desc = "Lava: hover" })
  end,
})
vim.lsp.enable("lava")

-- Inlay hints without a background of their own, only their text color.
-- Again after each colorscheme, which sets the group anew
local function plain_inlay_hints()
  local hl = vim.api.nvim_get_hl(0, { name = "LspInlayHint", link = false })
  hl.bg = nil
  hl.ctermbg = nil
  vim.api.nvim_set_hl(0, "LspInlayHint", hl)
end
plain_inlay_hints()
vim.api.nvim_create_autocmd("ColorScheme", { callback = plain_inlay_hints })
